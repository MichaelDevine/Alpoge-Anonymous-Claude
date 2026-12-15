module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqPred48
import Proofs.MatrixLinear.ConvexMeasureNs2026SumLeMono

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace MatrixLinearNs1020
open CoreArithmeticNs170.Sub ConvexMeasureNs826 MatrixLinearNs254
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

variable {U : ℕ → M.Sub Unit}

def complex_analytic_mem_lem (U : ℕ → M.Sub Unit) : ConvexMeasureNs1988 M := fun e => sum_eq_of_has_deriv_lem fun j : Fin e => U j

theorem matrix_linear_le_of_matrix_mono_lem (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (complex_analytic_mem_lem U e).map T ≤ complex_analytic_mem_lem U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 _ _).2 fun i => ?_
  have sum : (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [matrix_sum_iff_lem_12]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((matrix_linear_iff_lem_502 _ x).1 hx j))

theorem mono_le_lem_56 (hU : Monotone U) (q e : ℕ) : (complex_analytic_mem_lem U e).map (trunc K q e) ≤ complex_analytic_mem_lem U q :=
  matrix_linear_le_of_matrix_mono_lem hU fun _ _ h => ite_eq_right h.ne

theorem mono_ne_zero_lem_8 (hU : Monotone U) : (complex_analytic_mem_lem U).ConvexMeasureNs82 := fun α β e =>
  matrix_linear_le_of_matrix_mono_lem hU fun i j h => by simp [matrixDef_328, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem matrix_linear_eq_of_mono_lem_10 (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (complex_analytic_mem_lem U (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = complex_analytic_mem_lem U e := by
  refine le_antisymm ?_ (matrix_iff_lem_18.1 (mono_ne_zero_lem_8 hU α β e))
  refine (matrix_le_lem_8 _ (matrix_iff_lem_18.1 (mono_le_lem_56 hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * matrixDef_328 α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [core_arithmetic_eq_of_matrix_lem_266, trunc]
  rw [submodule_matrix_abs_lt_lem]
  refine matrix_linear_eq_of_mono_lem_6 (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem matrix_linear_eq_of_mono_lem_8 (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    complex_analytic_mem_lem U e = (complex_analytic_mem_lem U q).tensorLiouvilleDef_10 (trunc K q e) := by
  refine le_antisymm (matrix_iff_lem_18.1 (mono_le_lem_56 hU q e)) fun x hx => (matrix_linear_iff_lem_502 _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : arithmeticAction M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [matrix_sum_iff_lem_12, trunc, Fin.val_inj]
    simpa only [coeff] using (matrix_linear_iff_lem_502 _ _).1 (matrix_linear_iff_of_matrix_lem.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (submodule_iff_lem_4 _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def coreArithmeticDef_22 (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : ConvexMeasureNs1988 M := fun e => (complex_analytic_mem_lem U e).map (matrixDef_736 g e)

theorem matrix_linear_eq_of_det_mono_lem_6 (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    coreArithmeticDef_22 g U e = (complex_analytic_mem_lem U q).tensorLiouvilleDef_10 (matrixMatrixDef_86 g q e) := by
  have unit := (det_ne_zero_of_matrix_lem_50 hg e).isUnit
  rw [coreArithmeticDef_22, matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    matrix_linear_eq_of_mono_lem_8 hU hq e, submodule_matrix_abs_lt_lem, matrixMatrixDef_86]

theorem det_eq_lem_196 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : matrixDef_328 α β e * matrixDef_736 g e = matrixDef_736 g (e + 1) *
    matrixDef_328 ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [CoreArithmeticDirectedNs.core_arithmetic_eq_of_matrix_lem_860]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem det_mono_ne_zero_lem_2 (hg : g.det ≠ 0) (hU : Monotone U) : (coreArithmeticDef_22 g U).ConvexMeasureNs82 := fun α β e => by
  rw [coreArithmeticDef_22, coreArithmeticDef_22, matrix_eq_lem_46, det_eq_lem_196 hg, ← matrix_eq_lem_46]
  exact matrix_le_lem_6 _ (mono_ne_zero_lem_8 hU _ _ e)

theorem matrix_linear_eq_of_det_mono_lem (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (coreArithmeticDef_22 g U (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = coreArithmeticDef_22 g U e := by
  rw [← matrix_linear_eq_of_matrix_det_lem_78 (det_ne_zero_of_matrix_lem_50 hg e) (tensorLiouvilleDef_10 _ _), submodule_matrix_abs_lt_lem, det_eq_lem_196 hg, ← submodule_matrix_abs_lt_lem, coreArithmeticDef_22,
    matrix_linear_eq_of_matrix_det_lem_36 (det_ne_zero_of_matrix_lem_50 hg _), matrix_linear_eq_of_mono_lem_10 hU _ (div_ne_zero h hg), coreArithmeticDef_22]

end MatrixLinearNs1020
end ConvexMeasureNs2026
end PlacedTensorLiouville
