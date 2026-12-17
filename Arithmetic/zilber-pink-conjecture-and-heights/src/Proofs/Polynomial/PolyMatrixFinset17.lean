module

public import Proofs.Polynomial.PolyMatrixDet40
import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2280
open aux_sym_10033 AuxStruct26.Sub
variable {k : ℕ}

def aux_sym_595 (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => polyMatrixCoeffDef_3 (X ^ (p.2 : ℕ)) e e' r p.1

def polyMatrixProdDef (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, polyMatrixDef_9 (aux_sym_9587 v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem matrix_i_sup_lem_3 {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((AuxStruct26.Sub.aux_decl_151 S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (Matrix.of fun r p => t p.2 r p.1 : Matrix κ (ι × J) K) *
      (matrixDef_26 K fun i : ι => (i, j)).transpose = t j :=
    fun j => Matrix.ext fun r i => by simp [Matrix.mul_apply, matrixDef_26]
  refine le_antisymm (AuxStruct26.Sub.iff_of_matrix_lem_7.2 ?_) (iSup_le fun j => ?_)
  · rw [finset_eq_lem_34]
    refine finset_le_of_matrix_sum_lem _ _ (matrix_sum_eq_lem_5 K ι J) fun j => AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_
    rw [AuxStruct26.Sub.aux_eq_lem_195, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact AuxStruct26.Sub.aux_lem_91 _ (matrix_le_lem_55 S j)
variable (D : AuxStruct29 M k) {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem aux_eq_lem_3329 (e e' : ℕ) :
    D.aux_decl_813 e e' = (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e' - e + 1) => D.aux_decl_973 e).map (aux_sym_9362 K (aux_sym_595 e e')) := by
  rw [AuxStruct29.aux_decl_813, ← matrix_i_sup_lem_3]
  congr 1
  ext
  simp [aux_sym_595, polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow, apply_ite]
theorem aux_eq_lem_14038 (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (e e' : ℕ) :
    aux_sym_9362 K (polyMatrixCoeffDef_3 (polyMatrixProdDef aux_sym_9587 D.R) e e') = polyMatrixCoeffDef_3 D.aux_sym_6066 e e' := by
  have h : (polyMatrixProdDef aux_sym_9587 D.R).map (Int.castRingHom K) = D.aux_sym_6066 := by
    simp [polyMatrixProdDef, AuxStruct29.aux_sym_6066, polyMatrixDef_9, Polynomial.map_prod, hg]
  ext r i
  simp only [aux_sym_9362, Matrix.map_apply, polyMatrixCoeffDef_3, ← h, coeff_mul_X_pow', Polynomial.coeff_map]
  split_ifs <;> simp
theorem aux_lem_28348 [Infinite K] (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.aux_sym_5734) :
    (D.aux_sym_228.aux_sym_347 (p.1, p.2)).step (D.aux_sym_5734 - j) =
      (((AuxStruct26.Sub.aux_decl_151 fun _ => D.aux_decl_973 (j + 1)).map (aux_sym_9362 K (aux_sym_595 (j + 1) (j + 1 + 2 * D.aux_sym_5734)))).aux_sym_254
        (aux_sym_9362 K (polyMatrixCoeffDef_3 (polyMatrixProdDef aux_sym_9587 D.R) (j + 1) (j + 1 + 2 * D.aux_sym_5734)))).map
          (aux_sym_9362 K (aux_sym_8762 p (j + 1))) := by
  have he : aux_sym_8762 ((p.1 : K), (p.2 : K)) (j + 1) = aux_sym_9362 K (aux_sym_8762 p (j + 1)) := by
    ext; simp [aux_sym_8762]
  have hi : D.aux_sym_204 (D.aux_sym_5734 - j) = j + 1 := by
    rw [AuxStruct29.aux_sym_204, Int.ceil_sub_natCast, Int.ceil_natCast]; omega
  rw [D.aux_eq_lem_9634, hi, D.aux_eq_lem_8791 _ hp, AuxStruct29.aux_sym_10797,
    min_eq_left (by omega), aux_eq_lem_3329, aux_eq_lem_14038 D hg, he]
end Field

theorem aux_lem_20370 (e e' : ℕ) : matrixDef_16 (aux_sym_9362 ℚ (aux_sym_595 e e')) 1 := by
  intro r c
  simp only [aux_sym_9362, Matrix.map_apply, aux_sym_595, polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow]
  split_ifs <;> simp
theorem aux_lem_29607 (p : ℤ × ℤ) (j : ℕ) :
    matrixDef_16 (aux_sym_9362 ℚ (aux_sym_8762 p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  have hi := i.2
  have h : p.1.natAbs ^ (i : ℕ) * p.2.natAbs ^ (j + 1 - 1 - i) ≤ max p.1.natAbs p.2.natAbs ^ j :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]; congr 1; omega)
  simp only [aux_sym_9362, Matrix.map_apply, aux_sym_8762]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast h
variable {A : aux_sym_279} (E : aux_sym_279.AuxNs3693 A k)

theorem coeff_le_lem_11 (i : ℕ) :
    |(polyMatrixProdDef E.aux_sym_9587 E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.aux_sym_5734) := by
  have hH : ∀ v a b, |E.aux_sym_9587 v a b| ≤ E.H := fun v a b => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.aux_sym_9587 v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have key : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, polyMatrixDef_9 (E.aux_sym_9587 v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; simp [coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact AuxNs6798.coeff_le_of_poly_lem_46 ih (hH a 0 0) (hH a 0 1) _ i
  exact key _ i
theorem aux_lem_7593 (e e' : ℕ) :
    matrixDef_16 (aux_sym_9362 ℚ (polyMatrixCoeffDef_3 (polyMatrixProdDef E.aux_sym_9587 E.R) e e')) ((2 * E.H) ^ (2 * E.aux_sym_5734)) := by
  intro r c
  simp only [aux_sym_9362, Matrix.map_apply, polyMatrixCoeffDef_3, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast coeff_le_lem_11 E _
  · simp
end AuxNs2280
end aux_sym_4249
