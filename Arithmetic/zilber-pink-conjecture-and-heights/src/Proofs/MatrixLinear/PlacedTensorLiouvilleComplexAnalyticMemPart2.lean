module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqPred48Part2
import Proofs.MatrixLinear.ConvexMeasureNs2026ConvexMeasure1094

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
  rw [show (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j by funext; simp [arithmeticAction]]
  refine Submodule.sum_mem _ fun j _ => (lt_or_ge (i : ℕ) j).elim (fun h => by simp [hT i j h]) fun h => ?_
  exact Submodule.smul_mem _ _ (hU h ((matrix_linear_iff_lem_502 _ x).1 hx j))

theorem mono_le_lem_56 (hU : Monotone U) (q e : ℕ) : (complex_analytic_mem_lem U e).map (trunc K q e) ≤ complex_analytic_mem_lem U q := 
  matrix_linear_le_of_matrix_mono_lem hU fun _ _ h => by simp [trunc, h.ne]

theorem mono_ne_zero_lem_8 (hU : Monotone U) : (complex_analytic_mem_lem U).ConvexMeasureNs82 := fun _ _ _ =>
  matrix_linear_le_of_matrix_mono_lem hU fun i j h => by simp [matrixDef_328, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem matrix_linear_eq_of_mono_lem_10 (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (complex_analytic_mem_lem U (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = complex_analytic_mem_lem U e := by
  refine le_antisymm (fun x hx => ?_) (matrix_iff_lem_18.1 (mono_ne_zero_lem_8 hU α β e))
  refine (matrix_linear_eq_of_mono_lem_6 (T := .of fun i j : Fin e => matrixDef_328 α β e i.castSucc j) (fun _ _ h => hU h)
    (fun i j h => by simp [matrixDef_328, Fin.val_ne_of_ne h.ne, show (i : ℕ) ≠ j + 1 by omega])
      fun i => by simp [matrixDef_328, hβ]).le <| (matrix_linear_iff_lem_502 _ _).2 fun i => (matrix_linear_iff_lem_502 _ _).1 hx i.castSucc

theorem matrix_linear_eq_of_mono_lem_8 (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    complex_analytic_mem_lem U e = (complex_analytic_mem_lem U q).tensorLiouvilleDef_10 (trunc K q e) := by
  refine le_antisymm (matrix_iff_lem_18.1 (mono_le_lem_56 hU q e)) fun x hx => (matrix_linear_iff_lem_502 _ _).2 fun j => ?_
  by_cases h : (j : ℕ) < q
  · simpa [matrix_sum_iff_lem_12, trunc, Fin.val_inj] using (matrix_linear_iff_lem_502 _ _).1 hx ⟨j, h⟩
  · simp [top_le_iff.1 (hq ▸ hU (not_lt.1 h))]

private theorem matrix_linear_eq_of_matrix_det_lem_48 {n : ℕ} {F : Matrix (Fin n) (Fin n) K} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.tensorLiouvilleDef_10 F⁻¹ := matrix_linear_eq_of_matrix_lem_1352 (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

def coreArithmeticDef_22 (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : ConvexMeasureNs1988 M := fun e => (complex_analytic_mem_lem U e).map (matrixDef_736 g e)

theorem matrix_linear_eq_of_det_mono_lem_6 (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    coreArithmeticDef_22 g U e = (complex_analytic_mem_lem U q).tensorLiouvilleDef_10 (matrixMatrixDef_86 g q e) := by
  dsimp only [coreArithmeticDef_22]
  rw [matrix_linear_eq_of_matrix_det_lem_48 (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg e)), matrix_linear_eq_of_mono_lem_8 hU hq e, submodule_matrix_abs_lt_lem]; rfl

theorem det_eq_lem_196 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : matrixDef_328 α β e * matrixDef_736 g e = matrixDef_736 g (e + 1) *
    matrixDef_328 ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  set a := (α * g 1 1 - β * g 1 0) / g.det
  set b := (g 0 0 * β - g 0 1 * α) / g.det
  have hL : C α * X + C β = matrixMatrixDef_274 g 0 * C a + matrixMatrixDef_274 g 1 * C b := by
    obtain ⟨h1, h2⟩ : a * g 0 0 + b * g 1 0 = α ∧ a * g 0 1 + b * g 1 1 = β := by
      constructor <;> (simp only [a, b]; field_simp; rw [Matrix.det_fin_two]; ring)
    rw [← h1, ← h2]
    simp only [matrixMatrixDef_274, map_add, map_mul]
    ring
  ext i j
  rw [matrix_coeff_eq_lem_4, show matrixDef_736 g e = det_ne_zero_of_lin_indep_lem _ e from rfl, core_arithmetic_eq_of_nat_deg_lem_24 _ (nat_deg_lt_of_matrix_lem g)]
  have hm (k : Fin (e + 1)) : matrixDef_328 a b e k j = (if k = j.succ then a else 0) + if k = j.castSucc then b else 0 := by
    simp [matrixDef_328, Fin.ext_iff]
  simp only [Matrix.mul_apply, hm, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, det_ne_zero_of_lin_indep_lem, matrixDef_736]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add, Fin.val_succ, Fin.val_castSucc,
    show e + 1 - 1 - (j + 1 : ℕ) = e - 1 - j by omega, show e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 by omega, hL]
  ring_nf

theorem det_mono_ne_zero_lem_2 (hg : g.det ≠ 0) (hU : Monotone U) : (coreArithmeticDef_22 g U).ConvexMeasureNs82 := fun α β e => by
  rw [coreArithmeticDef_22, coreArithmeticDef_22, matrix_eq_lem_46, det_eq_lem_196 hg, ← matrix_eq_lem_46]
  exact matrix_le_lem_6 _ (mono_ne_zero_lem_8 hU _ _ e)

theorem matrix_linear_eq_of_det_mono_lem (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (coreArithmeticDef_22 g U (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = coreArithmeticDef_22 g U e := by
  have hu := fun n => isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg n)
  dsimp only [coreArithmeticDef_22]
  rw [matrix_linear_eq_of_matrix_det_lem_48 (hu _), matrix_linear_eq_of_matrix_det_lem_48 (hu _), submodule_matrix_abs_lt_lem,
    ← Matrix.mul_nonsing_inv_cancel_right _ (matrixDef_328 α β e) (hu e), det_eq_lem_196 hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (hu _), ← submodule_matrix_abs_lt_lem, matrix_linear_eq_of_mono_lem_10 hU _ (div_ne_zero h hg)]

end MatrixLinearNs1020
end ConvexMeasureNs2026
end PlacedTensorLiouville
