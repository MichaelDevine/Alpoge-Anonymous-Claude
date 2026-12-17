module

public import Proofs.Matrix.MatrixSubmoduleNnrealExists
public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Measure.MeasureIntegralMatrixEq5
public import Proofs.Measure.MeasurePolyMatrixEq16
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasureIntegrableIntegralLe53

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

variable {A : aux_sym_279} {k : ℕ}

def detDef_18 (E : aux_sym_279.AuxNs3693 A k) (R : Fin k → ℕ) (h : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (R v)) :
    aux_sym_10033.AuxStruct29 A.M k where
  g := E.g
  det := E.det
  aux_sym_6434 := E.aux_sym_6434
  z := E.z
  R := R
  int := h

theorem aux_eq_lem_10750 (E : aux_sym_279.AuxNs3693 A k) (R : Fin k → ℕ) (h : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (R v))
    (h₀ : E.aux_sym_10349 (0, 1)) : (detDef_18 E R h).aux_sym_347 (0, 1) = E.aux_sym_347 (0, 1) := by
  have h₀' : (detDef_18 E R h).aux_sym_10349 (0, 1) := h₀
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h₀', ← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h₀]
  have key := aux_sym_10033.sum_eq_lem_482 E.toAuxStruct29 (detDef_18 E R h) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [detDef_18]⟩) (fun v => by simp [detDef_18])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : ℚ), (1 : ℚ)) 1 one_ne_zero
  simpa using key

theorem aux_eq_lem_9376 (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (n * s v)) (e : ℕ) :
    (detDef_18 E (fun v => n * s v) h).aux_decl_973 e = iInfDef_7 E s n e := by
  simp only [aux_sym_10033.AuxStruct29.aux_decl_973, iInfDef_7, auxDef_3330, detDef_18]
  push_cast
  rfl


theorem sum_lem_198 (E : aux_sym_279.AuxNs3693 A k) (h₀ : E.aux_sym_10349 (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (n * s v)) (j : ℕ) :
    (E.aux_sym_347 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : ℚ), (1 : ℚ)) (j + 1)) (iInfDef_7 E s n (j + 1)) := by
  have h₀' : (detDef_18 E (fun v => n * s v) h).aux_sym_10349 (0, 1) := h₀
  have key := AuxNs6798.aux_eq_lem_7220 (detDef_18 E (fun v => n * s v) h) h₀' j
  rw [aux_eq_lem_10750 E _ h h₀, aux_eq_lem_9376] at key
  have h_step_10213 : ((detDef_18 E (fun v => n * s v) h).aux_sym_5734 : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_18, Finset.mul_sum]
  rw [h_step_10213] at key
  exact key

theorem sum_le_lem_250 (E : aux_sym_279.AuxNs3693 A k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : AuxNs5809 E s W) {N : ℕ} (hN : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : ℚ), (1 : ℚ)) e) (iInfDef_7 E s ((N : ℤ) - t) e) =
        (E.aux_sym_347 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (sum_lem_198 E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have aux_sym_6589 := sum_lem_49 E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at aux_sym_6589
    rw [← aux_sym_6589, ih (by omega)]
    congr 1
    push_cast
    ring

theorem aux_lem_2775 (E : aux_sym_279.AuxNs3693 A k) : A.AuxNs1526 (E.aux_sym_347 (0, 1)) :=
  aux_sym_279.aux_lem_29929 E.toAuxStruct29 E.fin ((0 : ℚ), (1 : ℚ))

theorem sum_lem_106 (E : aux_sym_279.AuxNs3693 A k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (m * s v)) : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) (m * ∑ v, s v) := by
  have key := aux_sym_10033.AuxStruct29.aux_lem_3719 (detDef_18 E (fun v => m * s v) hm) (p := ((0 : ℚ), (1 : ℚ)))
    (by simp)
  have h₀' : (detDef_18 E (fun v => m * s v) hm).aux_sym_10349 (0, 1) := h₀
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h₀', aux_eq_lem_10750 E _ hm h₀] at key
  have h_step_10213 : (detDef_18 E (fun v => m * s v) hm).aux_sym_5734 = m * ∑ v, s v := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_18, Finset.mul_sum]
  rwa [h_step_10213] at key

theorem finset_sum_eq_lem_7 (d : AuxNs273 A) {y : A.M.F} (hy : A.AuxNs1526 y) {R : ℕ} (hR : aux_sym_10033.AuxNs2652 y R) :
    d.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  rw [← d.aux_eq_lem_2290, d.finset_sum_eq_lem_72 (aux_sym_279.AuxNs3.triv A) hy hR]
  simp [d.aux_eq_lem_12969]

end aux_sym_9833
