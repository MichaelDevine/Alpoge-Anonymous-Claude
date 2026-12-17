module

public import Proofs.Measure.MeasurableMeasureIntegrableEq55
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasureMatrixEventuallyMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

def matrixDef_50 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

def matrixDef_75 (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * matrixDef_277 matrixDef_50 e

theorem aux_eq_lem_5449 (K : Type) [Field K] (q e : ℕ) :
    matrixDef_76 (aux_sym_439 (OnePoint.infty : OnePoint K)) q e = aux_sym_9362 K (matrixDef_75 q e) := by
  have hmul : aux_sym_439 (OnePoint.infty : OnePoint K) * matrixDef_50.map (Int.castRingHom K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aux_sym_439, matrixDef_50, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (matrixDef_277 (aux_sym_439 (OnePoint.infty : OnePoint K)) e)⁻¹ =
      matrixDef_277 (matrixDef_50.map (Int.castRingHom K)) e := by
    apply Matrix.inv_eq_left_inv
    rw [← eq_of_matrix_lem_552, hmul, matrix_eq_lem_212]
  have aux_sym_6778 : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  unfold matrixDef_76 matrixDef_75
  rw [hinv]
  show _ = (trunc ℤ q e * matrixDef_277 matrixDef_50 e).map (Int.castRingHom K)
  rw [Matrix.map_mul, aux_sym_6778, eq_of_matrix_ring_hom_lem_38]

variable (P : Nat.Primes)

theorem aux_injective_lem_192 : Function.Injective (aux_sym_4640 P) := by
  intro v w hvw
  have h := (CharP.natCast_eq_natCast (aux_sym_7243 P) (P : ℕ)).1 hvw
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt v) (ZMod.val_lt w))

theorem aux_injective_lem_152 : Function.Injective (aux_sym_2053 P) := fun _ _ h => aux_injective_lem_192 P (OnePoint.coe_injective h)

theorem ne_of_zmod_lem_7 (v : ZMod P) : aux_sym_2053 P v ≠ OnePoint.infty := OnePoint.coe_ne_infty _

open Classical in
def finsetDef_247 : Finset (OnePoint (aux_sym_7243 P)) := insert OnePoint.infty (Finset.univ.image (aux_sym_2053 P))

theorem zmod_sum_eq_lem_12 {β : Type} [AddCommMonoid β] (f : OnePoint (aux_sym_7243 P) → β) :
    ∑ s ∈ finsetDef_247 P, f s = f OnePoint.infty + ∑ v : ZMod P, f (aux_sym_2053 P v) := by
  classical
  unfold finsetDef_247
  rw [Finset.sum_insert, Finset.sum_image (fun a _ b _ h => aux_injective_lem_152 P h)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun v => ne_of_zmod_lem_7 P v

theorem card_sum_eq_of_finset_lem {α β : Type} [AddCommMonoid β] (N : Finset α) (f : α → β) :
    ∑ i : Fin N.card, f (N.equivFin.symm i).1 = ∑ s ∈ N, f s := by
  rw [← Finset.sum_coe_sort N f]
  exact Equiv.sum_comp N.equivFin.symm (fun x => f x.1)

end aux_sym_9833
