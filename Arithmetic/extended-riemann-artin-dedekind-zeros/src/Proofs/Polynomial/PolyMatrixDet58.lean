module
public import Proofs.Polynomial.PolyMatrixSubmoduleLe2
public import Proofs.Polynomial.PolyMatrixDet45
import Proofs.Matrix.MatrixSubmoduleFinsetEq5

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs2650
open AuxStruct26.Sub aux_sym_3844 AuxNs777
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

variable {U : ℕ → M.Sub Unit}

def aux_sym_140 (U : ℕ → M.Sub Unit) : AuxStruct302 M := fun e => aux_sym_3244 fun j : Fin e => U j

theorem le_of_matrix_lem_127 (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (aux_sym_140 U e).map T ≤ aux_sym_140 U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 _ _).2 fun i => ?_
  rw [show (fun _ : Unit => aux_sym_47 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j by funext; simp [aux_sym_47]]
  refine Submodule.sum_mem _ fun j _ => (lt_or_ge (i : ℕ) j).elim (fun h => by simp [hT i j h]) fun h => ?_
  exact Submodule.smul_mem _ _ (hU h ((aux_iff_lem_857 _ x).1 hx j))

theorem aux_le_lem_4695 (hU : Monotone U) (q e : ℕ) : (aux_sym_140 U e).map (trunc K q e) ≤ aux_sym_140 U q := 
  le_of_matrix_lem_127 hU fun _ _ h => by simp [trunc, h.ne]

theorem aux_lem_20630 (hU : Monotone U) : (aux_sym_140 U).AuxNs387 := fun _ _ _ =>
  le_of_matrix_lem_127 hU fun i j h => by simp [auxDef_4167, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem aux_eq_lem_11685 (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (aux_sym_140 U (e + 1)).aux_sym_254 (auxDef_4167 α β e) = aux_sym_140 U e := by
  refine le_antisymm (fun x hx => ?_) (iff_of_matrix_lem_7.1 (aux_lem_20630 hU α β e))
  refine (aux_eq_lem_8513 (T := .of fun i j : Fin e => auxDef_4167 α β e i.castSucc j) (fun _ _ h => hU h)
    (fun i j h => by simp [auxDef_4167, Fin.val_ne_of_ne h.ne, show (i : ℕ) ≠ j + 1 by omega])
      fun i => by simp [auxDef_4167, hβ]).le <| (aux_iff_lem_857 _ _).2 fun i => (aux_iff_lem_857 _ _).1 hx i.castSucc

theorem aux_eq_lem_10777 (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    aux_sym_140 U e = (aux_sym_140 U q).aux_sym_254 (trunc K q e) := by
  refine le_antisymm (iff_of_matrix_lem_7.1 (aux_le_lem_4695 hU q e)) fun x hx => (aux_iff_lem_857 _ _).2 fun j => ?_
  by_cases h : (j : ℕ) < q
  · simpa [aux_sym_9294, trunc, Fin.val_inj] using (aux_iff_lem_857 _ _).1 hx ⟨j, h⟩
  · simp [top_le_iff.1 (hq ▸ hU (not_lt.1 h))]

private theorem eq_of_matrix_det_lem_33 {n : ℕ} {F : Matrix (Fin n) (Fin n) K} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.aux_sym_254 F⁻¹ := eq_of_matrix_lem_882 (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

def aux_sym_118 (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : AuxStruct302 M := fun e => (aux_sym_140 U e).map (matrixDef_277 g e)

theorem eq_of_det_lem_38 (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    aux_sym_118 g U e = (aux_sym_140 U q).aux_sym_254 (matrixDef_76 g q e) := by
  dsimp only [aux_sym_118]
  rw [eq_of_matrix_det_lem_33 (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg e)), aux_eq_lem_10777 hU hq e, aux_eq_lem_255]; rfl

theorem det_eq_lem_37 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : auxDef_4167 α β e * matrixDef_277 g e = matrixDef_277 g (e + 1) *
    auxDef_4167 ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  set a := (α * g 1 1 - β * g 1 0) / g.det
  set b := (g 0 0 * β - g 0 1 * α) / g.det
  have hL : C α * X + C β = polyMatrixDef_9 g 0 * C a + polyMatrixDef_9 g 1 * C b := by
    obtain ⟨h1, h2⟩ : a * g 0 0 + b * g 1 0 = α ∧ a * g 0 1 + b * g 1 1 = β := by
      constructor <;> (simp only [a, b]; field_simp; rw [Matrix.det_fin_two]; ring)
    rw [← h1, ← h2]
    simp only [polyMatrixDef_9, map_add, map_mul]
    ring
  ext i j
  rw [aux_sym_1805, show matrixDef_277 g e = aux_sym_3327 _ e from rfl, eq_of_poly_lem_270 _ (poly_lt_of_matrix_lem g)]
  have hm (k : Fin (e + 1)) : auxDef_4167 a b e k j = (if k = j.succ then a else 0) + if k = j.castSucc then b else 0 := by
    simp [auxDef_4167, Fin.ext_iff]
  simp only [Matrix.mul_apply, hm, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, aux_sym_3327, matrixDef_277]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add, Fin.val_succ, Fin.val_castSucc,
    show e + 1 - 1 - (j + 1 : ℕ) = e - 1 - j by omega, show e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 by omega, hL]
  ring_nf

theorem of_det_lem_21 (hg : g.det ≠ 0) (hU : Monotone U) : (aux_sym_118 g U).AuxNs387 := fun α β e => by
  rw [aux_sym_118, aux_sym_118, aux_eq_lem_195, det_eq_lem_37 hg, ← aux_eq_lem_195]
  exact aux_lem_91 _ (aux_lem_20630 hU _ _ e)

theorem eq_of_det_lem_4 (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (aux_sym_118 g U (e + 1)).aux_sym_254 (auxDef_4167 α β e) = aux_sym_118 g U e := by
  have hu := fun n => isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg n)
  dsimp only [aux_sym_118]
  rw [eq_of_matrix_det_lem_33 (hu _), eq_of_matrix_det_lem_33 (hu _), aux_eq_lem_255,
    ← Matrix.mul_nonsing_inv_cancel_right _ (auxDef_4167 α β e) (hu e), det_eq_lem_37 hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (hu _), ← aux_eq_lem_255, aux_eq_lem_11685 hU _ (div_ne_zero h hg)]

end AuxNs2650
end aux_sym_10033
end aux_sym_4249
