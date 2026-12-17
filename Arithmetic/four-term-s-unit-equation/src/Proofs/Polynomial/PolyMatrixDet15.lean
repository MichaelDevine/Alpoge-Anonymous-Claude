module

public import Proofs.Measure.MeasurePolyMatrixEq11
public import Proofs.Measure.MeasurePolyFilter
import Proofs.Polynomial.PolyMatrixEnnrealEq
import Proofs.Matrix.MatrixSubmoduleFinsetLe2

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace aux_sym_10033
namespace AuxNs6545
open AuxStruct26 AuxStruct26.Sub
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def aux_decl_349 (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (aux_sym_3244 fun j : Fin e => X j).map (matrixDef_277 g e)

theorem eq_of_det_lem_6 (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixDef_277 g e) = A.aux_sym_254 (matrixDef_277 g⁻¹ e) :=
  eq_of_matrix_lem_882 (by rw [← eq_of_matrix_lem_552, Matrix.nonsing_inv_mul g hg.isUnit, matrix_eq_lem_212])
    (by rw [← eq_of_matrix_lem_552, Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_lem_212]) A

theorem eq_of_det_lem_32 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : aux_decl_349 g X e = ⊤ := by
  simp only [aux_decl_349, hX, aux_eq_lem_13467, eq_of_det_lem_6 hg, eq_of_matrix_lem_10]

private theorem aux_eq_zero_lem_1587 {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    matrixDef_277 u e i j = 0 := by
  rw [matrixDef_277, polyMatrixDef_9, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem le_of_det_lem_13 (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    aux_decl_349 g' X e ≤ aux_decl_349 g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [aux_decl_349, eq, eq_of_matrix_lem_552, ← Sub.aux_eq_lem_195]
  exact Sub.aux_lem_91 _ (aux_le_lem_9292 (fun _ _ hij => hX hij) fun _ _ => aux_eq_zero_lem_1587 hu)

theorem eq_of_det_lem_22 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    aux_decl_349 g' X e = aux_decl_349 g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (le_of_det_lem_13 hg h hX e) (le_of_det_lem_13 hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem aux_eq_lem_4183 {e : ℕ} (y : Fin e → M.W) : aux_sym_47 M.W (auxDef_4167 (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [aux_sym_9294, auxDef_4167, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem aux_eq_lem_12447 {e : ℕ} (y : Fin e → M.W) : aux_sym_47 M.W (auxDef_4167 (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [aux_sym_9294, auxDef_4167, fun j : Fin e => j.2.ne']
  · simp [aux_sym_9294, auxDef_4167, Fin.val_inj]

private theorem aux_eq_lem_14967 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (aux_sym_3244 fun j : Fin (e + 1) => X' j) = (aux_sym_3244 fun j : Fin e => X j).map (auxDef_4167 1 0 e) := by
  refine Sub.ext fun x => (aux_iff_lem_857 _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.aux_sym_206, aux_iff_lem_857, aux_eq_lem_4183, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem aux_eq_lem_8851 (X : ℕ → M.Sub Unit) (e : ℕ) :
    (aux_sym_3244 fun j : Fin (e + 1) => X j).aux_sym_254 (auxDef_4167 0 1 e) = aux_sym_3244 fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.iff_of_matrix_lem, aux_iff_lem_857, aux_eq_lem_12447, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem aux_eq_lem_3275 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    aux_decl_349 g X' (e + 1) = (aux_decl_349 g X e).map (auxDef_4167 (g 0 0) (g 0 1) e) := by
  rw [aux_decl_349, aux_decl_349, aux_eq_lem_14967 h₀ h, Sub.aux_eq_lem_195, Sub.aux_eq_lem_195, AuxNs1519.aux_lem_32570]
  simp

private theorem eq_of_det_lem_5 (hg : g.det ≠ 0) (e : ℕ) :
    (aux_decl_349 g X (e + 1)).aux_sym_254 (auxDef_4167 (g 1 0) (g 1 1) e) = aux_decl_349 g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [aux_decl_349, aux_decl_349, eq_of_det_lem_6 hg, eq_of_det_lem_6 hg, aux_eq_lem_255, AuxNs1519.aux_lem_32570, inv, inv,
    ← aux_eq_lem_255, ← aux_eq_lem_8851 X e]
  simp

theorem eq_of_det_lem_27 (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (aux_decl_349 g X (e + 1)).aux_sym_254 (auxDef_4167 α β e) = aux_decl_349 g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← eq_of_det_lem_22 hg det row hX, ← eq_of_det_lem_22 hg det row hX]
  exact eq_of_det_lem_5 det e

end AuxNs6545
end aux_sym_10033
end aux_sym_4249
