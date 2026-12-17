module

public import Proofs.Polynomial.PolyMatrixDet7
import Proofs.Matrix.MatrixLinearMapRingHom11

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

def polyMatrixProdDef (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] := ∏ v, polyMatrixDef_9 (aux_sym_9587 v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem matrix_i_sup_lem_3 {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((AuxStruct26.Sub.aux_decl_151 S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : aux_sym_47 M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, aux_sym_47 M.W (t j) fun i => x (i, j) := by
      funext r
      simp [aux_sym_9294, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, aux_sym_46.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (matrixDef_26 K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, matrixDef_26]
    rw [block, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact AuxStruct26.Sub.aux_lem_91 _ (matrix_le_lem_55 S j)

variable (D : AuxStruct29 M k) {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem aux_eq_lem_3329 (e e' : ℕ) :
    D.aux_decl_813 e e' = (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e' - e + 1) => D.aux_decl_973 e).map (aux_sym_9362 K (aux_sym_595 e e')) := by
  rw [AuxStruct29.aux_decl_813, ← matrix_i_sup_lem_3]
  congr 1
  ext r p
  simpa [aux_sym_595] using (congrFun₂ (eq_of_poly_ring_hom_lem_10 (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem aux_eq_lem_14038 (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (e e' : ℕ) :
    aux_sym_9362 K (polyMatrixCoeffDef_3 (polyMatrixProdDef aux_sym_9587 D.R) e e') = polyMatrixCoeffDef_3 D.aux_sym_6066 e e' := by
  refine (eq_of_poly_ring_hom_lem_10 (Int.castRingHom K) _ e e').trans (congrArg (polyMatrixCoeffDef_3 · e e') ?_)
  simp [polyMatrixProdDef, AuxStruct29.aux_sym_6066, polyMatrixDef_9, hg, Polynomial.map_prod]

theorem aux_lem_28348 [Infinite K] (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.aux_sym_5734) :
    (D.aux_sym_228.aux_sym_347 (p.1, p.2)).step (D.aux_sym_5734 - j) =
      (((AuxStruct26.Sub.aux_decl_151 fun _ => D.aux_decl_973 (j + 1)).map (aux_sym_9362 K (aux_sym_595 (j + 1) (j + 1 + 2 * D.aux_sym_5734)))).aux_sym_254
        (aux_sym_9362 K (polyMatrixCoeffDef_3 (polyMatrixProdDef aux_sym_9587 D.R) (j + 1) (j + 1 + 2 * D.aux_sym_5734)))).map (aux_sym_9362 K (aux_sym_8762 p (j + 1))) := by
  have idx : D.aux_sym_204 (D.aux_sym_5734 - j) = j + 1 := by
    rw [AuxStruct29.aux_sym_204, show (D.aux_sym_5734 - j : ℝ) = ((D.aux_sym_5734 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.aux_eq_lem_9634, idx, D.aux_eq_lem_8791 _ hp, AuxStruct29.aux_sym_10797, min_eq_left (by omega), ← aux_eq_lem_3329, aux_eq_lem_14038 D hg]
  exact congrArg (AuxStruct26.Sub.map · _) (eq_of_ring_hom_lem_368 (Int.castRingHom K) p _).symm
end Field

theorem aux_lem_20370 (e e' : ℕ) : matrixDef_16 (aux_sym_9362 ℚ (aux_sym_595 e e')) 1 := by
  intro r p
  simp only [aux_sym_595, polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem aux_lem_29607 (p : ℤ × ℤ) (j : ℕ) :
    matrixDef_16 (aux_sym_9362 ℚ (aux_sym_8762 p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (aux_sym_8762 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [aux_sym_8762, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : aux_sym_279} (E : aux_sym_279.AuxNs3693 A k)

theorem coeff_le_lem_11 (i : ℕ) : |(polyMatrixProdDef E.aux_sym_9587 E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.aux_sym_5734) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, polyMatrixDef_9 (E.aux_sym_9587 v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s aux_sym_6589 ih =>
      intro i
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589, mul_comm, mul_add, add_comm, pow_add]
      exact AuxNs6798.coeff_le_of_poly_lem_46 ih (AuxNs6798.aux_le_lem_6953 E v 0 0) (AuxNs6798.aux_le_lem_6953 E v 0 1) _ i
  exact part Finset.univ i

theorem aux_lem_7593 (e e' : ℕ) :
    matrixDef_16 (aux_sym_9362 ℚ (polyMatrixCoeffDef_3 (polyMatrixProdDef E.aux_sym_9587 E.R) e e')) ((2 * E.H) ^ (2 * E.aux_sym_5734)) := by
  intro r i
  have int : |polyMatrixCoeffDef_3 (polyMatrixProdDef E.aux_sym_9587 E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.aux_sym_5734) := by
    rw [polyMatrixCoeffDef_3, coeff_mul_X_pow']
    split_ifs
    · exact coeff_le_lem_11 E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end AuxNs2280
end aux_sym_4249
