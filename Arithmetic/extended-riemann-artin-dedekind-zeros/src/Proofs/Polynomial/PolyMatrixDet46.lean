module
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasurePolySubmodule2
import Proofs.Polynomial.PolyMatrixDetEq23
import Proofs.Matrix.MatrixSubmoduleFinsetEq5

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
    A.map (matrixDef_277 g e) = A.aux_sym_254 (matrixDef_277 g⁻¹ e) := by
  refine AuxStruct26.Sub.eq_of_matrix_lem_882 ?_ ?_ A <;> simp [← eq_of_matrix_lem_552, hg, matrix_eq_lem_212]

theorem eq_of_det_lem_32 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : aux_decl_349 g X e = ⊤ := by
  simp only [aux_decl_349, hX, aux_eq_lem_13467, eq_of_det_lem_6 hg, AuxStruct26.Sub.eq_of_matrix_lem_10]

private theorem aux_eq_zero_lem_1587 {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    matrixDef_277 u e i j = 0 := by
  show (polyMatrixDef_9 u 0 ^ (j : ℕ) * polyMatrixDef_9 u 1 ^ (e - 1 - j)).coeff i = 0
  refine Polynomial.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left ?_ _) i h
  simp [polyMatrixDef_9, hu, mul_pow]

private theorem le_of_det_lem_13 (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    aux_decl_349 g' X e ≤ aux_decl_349 g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have aux_sym_3145 : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    simp_rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu]
    simp
  rw [aux_decl_349, aux_decl_349, ← Matrix.nonsing_inv_mul_cancel_right g g' hu, eq_of_matrix_lem_552, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_9292 (fun a b hab => hX hab) fun i j hij => aux_eq_zero_lem_1587 aux_sym_3145 hij)

theorem eq_of_det_lem_22 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    aux_decl_349 g' X e = aux_decl_349 g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun k => by simp [h])
  refine le_antisymm (le_of_det_lem_13 hg h hX e) (le_of_det_lem_13 hg' (c := c⁻¹) ?_ hX e)
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem aux_eq_lem_4183 {e : ℕ} (y : Fin e → M.W) : aux_sym_47 M.W (auxDef_4167 (1 : K) 0 e) y = Fin.cons 0 y := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [aux_sym_9294, auxDef_4167, Fin.val_inj]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all

private theorem aux_eq_lem_12447 {e : ℕ} (y : Fin e → M.W) : aux_sym_47 M.W (auxDef_4167 (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [aux_sym_9294, auxDef_4167, Fin.val_inj, fun i : Fin e => i.isLt.ne']

private theorem aux_eq_lem_14967 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (aux_sym_3244 fun j : Fin (e + 1) => X' j) = (aux_sym_3244 fun j : Fin e => X j).map (auxDef_4167 1 0 e) := by
  ext x
  rw [AuxStruct26.Sub.aux_sym_206, aux_iff_lem_857]
  simp_rw [aux_eq_lem_4183]
  constructor
  · intro hx
    have h0 : x 0 = 0 := congrFun (by simpa [h₀] using hx 0) ()
    refine ⟨Fin.tail x, (aux_iff_lem_857 _ _).2 fun j => by simpa [h, Fin.tail] using hx j.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [h₀]
      rfl
    · simpa [h] using (aux_iff_lem_857 _ _).1 hy j

private theorem aux_eq_lem_8851 (X : ℕ → M.Sub Unit) (e : ℕ) :
    (aux_sym_3244 fun j : Fin (e + 1) => X j).aux_sym_254 (auxDef_4167 0 1 e) = aux_sym_3244 fun j : Fin e => X j := by
  ext y
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_12447, aux_iff_lem_857, aux_iff_lem_857, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, and_iff_left_iff_imp]
  exact fun _ => (X e).1.zero_mem

theorem aux_eq_lem_3275 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    aux_decl_349 g X' (e + 1) = (aux_decl_349 g X e).map (auxDef_4167 (g 0 0) (g 0 1) e) := by
  simp [aux_decl_349, aux_eq_lem_14967 h₀ h, AuxStruct26.Sub.aux_eq_lem_195, AuxNs1519.aux_lem_32570]

private theorem eq_of_det_lem_5 (hg : g.det ≠ 0) (e : ℕ) :
    (aux_decl_349 g X (e + 1)).aux_sym_254 (auxDef_4167 (g 1 0) (g 1 1) e) = aux_decl_349 g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hm : matrixDef_277 g⁻¹ (e + 1) * auxDef_4167 (g 1 0) (g 1 1) e = auxDef_4167 (0 : K) 1 e * matrixDef_277 g⁻¹ e := by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hu) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp [AuxNs1519.aux_lem_32570, h1]
  rw [aux_decl_349, aux_decl_349, eq_of_det_lem_6 hg, eq_of_det_lem_6 hg, AuxStruct26.Sub.aux_eq_lem_255, hm, ← AuxStruct26.Sub.aux_eq_lem_255, aux_eq_lem_8851]

theorem eq_of_det_lem_27 (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (aux_decl_349 g X (e + 1)).aux_sym_254 (auxDef_4167 α β e) = aux_decl_349 g X e := by
  have hg₁ : (!![g 0 0, g 0 1; α, β]).det ≠ 0 := by rw [Matrix.det_fin_two_of]; exact sub_ne_zero.2 h
  have aux_sym_10077 : (!![g 0 0, g 0 1; α, β]) 0 = (1 : K) • g 0 := by ext k; fin_cases k <;> simp
  simpa [eq_of_det_lem_22 hg hg₁ aux_sym_10077 hX] using eq_of_det_lem_5 (X := X) hg₁ e

end AuxNs6545
end aux_sym_10033
end aux_sym_4249
