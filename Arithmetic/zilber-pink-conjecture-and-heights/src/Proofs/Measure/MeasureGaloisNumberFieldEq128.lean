module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasurePolyMatrixEq16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs6195
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem matrix_det_eq_lem_69 (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    (toF t : Matrix (Fin 2) (Fin 2) L).det = ((t.det : 𝓞 L) : L) := by
  rw [toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem aux_ne_lem_260 {a0 a1 aux_sym_3389 aux_sym_8407 h_step_10996 h_step_55453 aux_sym_6475 aux_sym_7589 : L} (hc : h_step_10996 * aux_sym_7589 - h_step_55453 * aux_sym_6475 = 1)
    (hab : a0 * aux_sym_8407 ≠ a1 * aux_sym_3389) :
    (a0 * h_step_10996 + a1 * aux_sym_6475) * (aux_sym_3389 * h_step_55453 + aux_sym_8407 * aux_sym_7589) ≠ (a0 * h_step_55453 + a1 * aux_sym_7589) * (aux_sym_3389 * h_step_10996 + aux_sym_8407 * aux_sym_6475) := by
  intro hq
  apply hab
  linear_combination hq + (a1 * aux_sym_3389 - a0 * aux_sym_8407) * hc

def move {k : ℕ} (E : h.AuxNs4061 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ) (h_step_47210 : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ H') : h.AuxNs4061 k where
  g v := toF (E.aux_sym_9587 v * γ)
  det v := by
    rw [matrix_det_eq_lem_69, Matrix.det_mul, E.one, hγ, mul_one]
    exact one_ne_zero
  aux_sym_6434 := by
    intro v w hvw
    have h1 := E.aux_sym_6434 hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by
      rw [matrix_det_eq_lem_69, hγ]; rfl
    rw [Matrix.det_fin_two] at hc
    simp only [E.cast] at h1
    simp only [toF, Matrix.map_mul] at h1 hc ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact aux_ne_lem_260 hc h1
  z := E.z
  R := E.R
  int := E.int
  aux_sym_9587 v := E.aux_sym_9587 v * γ
  cast _ := rfl
  one v := by rw [Matrix.det_mul, E.one, hγ, one_mul]
  fin := E.fin
  H := H'
  one_le := h_step_47210
  bound := hb

variable {h}

theorem eq_of_number_field_matrix_lem {k : ℕ} (E : h.AuxNs4061 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_step_47210 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_step_47210 hb).aux_sym_5734 = E.aux_sym_5734 := rfl

theorem eq_of_number_field_matrix_lem_4 {k : ℕ} (E : h.AuxNs4061 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_step_47210 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_step_47210 hb).z = E.z := rfl

theorem aux_eq_lem_5096 {k : ℕ} (E : h.AuxNs4061 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_step_47210 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_step_47210 hb).H = H' := rfl

theorem aux_sym_3615 {k : ℕ} (E : h.AuxNs4061 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_step_47210 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.aux_sym_10349 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) : (move h E γ hγ H' h_step_47210 hb).aux_sym_10349 (0, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  have h2 := hp.2 v
  simp only [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast] at h2
  simp only [aux_sym_10033.AuxStruct29.aux_sym_378, move, toF, Matrix.map_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, zero_add,
    mul_one]
  simpa [Matrix.map_apply] using h2

theorem eq_of_number_field_matrix_lem_6 {k : ℕ} (E : h.AuxNs4061 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_step_47210 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.aux_sym_10349 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) :
    (move h E γ hγ H' h_step_47210 hb).aux_sym_347 (0, 1) = E.aux_sym_347 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by
  have hoff := aux_sym_3615 E γ hγ H' h_step_47210 hb hp
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ hoff, ← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ hp]
  have aux_sym_6395 : (toF γ : Matrix (Fin 2) (Fin 2) L).det ≠ 0 := by
    rw [matrix_det_eq_lem_69, hγ]; exact one_ne_zero
  rw [aux_sym_10033.eq_of_matrix_det_lem_36 E.toAuxStruct29 (move h E γ hγ H' h_step_47210 hb).toAuxStruct29 (toF γ) aux_sym_6395
    (fun v => by simp only [move, E.cast, toF, Matrix.map_mul]) rfl]
  simp [toF, Matrix.map_apply]

end AuxNs6195
end aux_sym_9833.Field
