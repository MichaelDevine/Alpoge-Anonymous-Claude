module
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Measure.MeasureGaloisNumberField287
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq19
public import Proofs.Measure.MeasureIntegralFilter9
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolyMatrixEq16
public import Proofs.Polynomial.PolyMatrixDetEq25
public import Proofs.Polynomial.PolySubmoduleFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem aux_lem_23224 (E : h.AuxNs4061 k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.AuxNs457 (iInfDef_7 E s n e) := by
  unfold iInfDef_7 auxDef_3330
  exact aux_sym_10033.AuxNs2650.i_inf_lem_4 fun v =>
    AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => (E.fin v).2 _)

theorem aux_eq_lem_11992 (E : h.AuxNs4061 k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (m * s v)) (e : ℕ) : iInfDef_7 E s (-(m : ℤ)) e = ⊤ := by
  simp only [iInfDef_7, auxDef_3330]
  refine iInf_eq_top.mpr fun v => ?_
  have aux_sym_5024 : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [aux_sym_5024, aux_sym_10033.aux_eq_lem_13467]
  apply AuxStruct26.Sub.eq_of_matrix_lem
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (aux_sym_10033.det_ne_zero_of_matrix_lem_22 (E.det v) e)

def detDef_18 (E : h.AuxNs4061 k) (R : Fin k → ℕ) (hR : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (R v)) : aux_sym_10033.AuxStruct29 h.W.M k where
  g := E.g
  det := E.det
  aux_sym_6434 := E.aux_sym_6434
  z := E.z
  R := R
  int := hR

theorem aux_eq_lem_10750 (E : h.AuxNs4061 k) (R : Fin k → ℕ) (hR : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (R v))
    (h₀ : E.aux_sym_10349 (0, 1)) : (detDef_18 E R hR).aux_sym_347 (0, 1) = E.aux_sym_347 (0, 1) := by
  have h₀' : (detDef_18 E R hR).aux_sym_10349 (0, 1) := h₀
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h₀', ← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h₀]
  have key := aux_sym_10033.sum_eq_lem_482 E.toAuxStruct29 (detDef_18 E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [detDef_18]⟩) (fun v => by simp [detDef_18])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem aux_lem_2775 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) : h.AuxNs1526 (E.aux_sym_347 (0, 1)) := by
  exact AuxNs6195.aux_lem_29929 h E h₀

theorem sum_lem_106 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (m * s v)) : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) (m * ∑ v, s v) := by
  have key := aux_sym_10033.AuxStruct29.aux_lem_3719 (detDef_18 E (fun v => m * s v) hm) (p := ((0 : L), (1 : L)))
    (by simp)
  have h₀' : (detDef_18 E (fun v => m * s v) hm).aux_sym_10349 (0, 1) := h₀
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h₀', aux_eq_lem_10750 E _ hm h₀] at key
  have h_step_10213 : (detDef_18 E (fun v => m * s v) hm).aux_sym_5734 = m * ∑ v, s v := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_18, Finset.mul_sum]
  rwa [h_step_10213] at key

theorem aux_eq_zero_lem_1728 {y : h.W.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.auxDef_6549 (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, h.aux_eq_zero_lem_958]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, h.aux_eq_zero_lem_1971]

theorem finset_sum_eq_lem_76 {y : h.W.M.F} (hy : h.AuxNs1526 y) {R : ℕ} (hR : aux_sym_10033.AuxNs2652 y R) :
    h.aux_decl_136 y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.auxDef_6549 (y.step i) := by
  show -∫ a, h.auxDef_6549 (y.step a) = _
  rw [hR.integral_lem_8 (fun S => h.auxDef_6549 S) h.aux_eq_zero_lem_1971 h.aux_eq_zero_lem_958]

theorem aux_le_lem_9969 (S : h.W.M.Sub Unit) : aux_sym_3844.aux_sym_6360 S ≤ 1 := by
  calc _ ≤ aux_sym_3844.aux_sym_6360 (⊤ : h.W.M.Sub Unit) := aux_sym_3844.aux_sym_4351.monotone le_top
    _ = 1 := by rw [aux_sym_3844.aux_eq_lem_930, h.W.mass]; simp

end AuxNs4158
end aux_sym_9833.Field
