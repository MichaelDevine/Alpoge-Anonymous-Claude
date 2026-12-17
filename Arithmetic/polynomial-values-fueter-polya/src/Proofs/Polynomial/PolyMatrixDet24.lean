module

public import Proofs.Polynomial.PolyMatrixTendstoEq
public import Proofs.Polynomial.PolyMatrixDet14
import Proofs.Matrix.MatrixSubmoduleFinsetLe2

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
  have sum : (fun _ : Unit => aux_sym_47 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [aux_sym_9294]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((aux_iff_lem_857 _ x).1 hx j))

theorem aux_le_lem_4695 (hU : Monotone U) (q e : ℕ) : (aux_sym_140 U e).map (trunc K q e) ≤ aux_sym_140 U q :=
  le_of_matrix_lem_127 hU fun _ _ h => ite_eq_right h.ne

theorem aux_lem_20630 (hU : Monotone U) : (aux_sym_140 U).AuxNs387 := fun α β e =>
  le_of_matrix_lem_127 hU fun i j h => by simp [auxDef_4167, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem aux_eq_lem_11685 (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (aux_sym_140 U (e + 1)).aux_sym_254 (auxDef_4167 α β e) = aux_sym_140 U e := by
  refine le_antisymm ?_ (iff_of_matrix_lem_7.1 (aux_lem_20630 hU α β e))
  refine (aux_lem_427 _ (iff_of_matrix_lem_7.1 (aux_le_lem_4695 hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * auxDef_4167 α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [eq_of_matrix_lem_275, trunc]
  rw [aux_eq_lem_255]
  refine aux_eq_lem_8513 (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem aux_eq_lem_10777 (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    aux_sym_140 U e = (aux_sym_140 U q).aux_sym_254 (trunc K q e) := by
  refine le_antisymm (iff_of_matrix_lem_7.1 (aux_le_lem_4695 hU q e)) fun x hx => (aux_iff_lem_857 _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : aux_sym_47 M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [aux_sym_9294, trunc, Fin.val_inj]
    simpa only [coeff] using (aux_iff_lem_857 _ _).1 (iff_of_matrix_lem.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (aux_lem_554 _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def aux_sym_118 (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : AuxStruct302 M := fun e => (aux_sym_140 U e).map (matrixDef_277 g e)

theorem eq_of_det_lem_38 (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    aux_sym_118 g U e = (aux_sym_140 U q).aux_sym_254 (matrixDef_76 g q e) := by
  have unit := (det_ne_zero_of_matrix_lem_22 hg e).isUnit
  rw [aux_sym_118, eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    aux_eq_lem_10777 hU hq e, aux_eq_lem_255, matrixDef_76]

theorem det_eq_lem_37 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : auxDef_4167 α β e * matrixDef_277 g e = matrixDef_277 g (e + 1) *
    auxDef_4167 ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [AuxNs1519.aux_lem_32570]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem of_det_lem_21 (hg : g.det ≠ 0) (hU : Monotone U) : (aux_sym_118 g U).AuxNs387 := fun α β e => by
  rw [aux_sym_118, aux_sym_118, aux_eq_lem_195, det_eq_lem_37 hg, ← aux_eq_lem_195]
  exact aux_lem_91 _ (aux_lem_20630 hU _ _ e)

theorem eq_of_det_lem_4 (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (aux_sym_118 g U (e + 1)).aux_sym_254 (auxDef_4167 α β e) = aux_sym_118 g U e := by
  rw [← eq_of_matrix_det_lem_43 (det_ne_zero_of_matrix_lem_22 hg e) (aux_sym_254 _ _), aux_eq_lem_255, det_eq_lem_37 hg, ← aux_eq_lem_255, aux_sym_118,
    eq_of_matrix_det_lem_26 (det_ne_zero_of_matrix_lem_22 hg _), aux_eq_lem_11685 hU _ (div_ne_zero h hg), aux_sym_118]

end AuxNs2650
end aux_sym_10033
end aux_sym_4249
