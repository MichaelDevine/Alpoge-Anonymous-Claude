import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

theorem aux_lem_9684 : auxDef_1053 := by
  intro E P _ _ v r a ⟨Q₁, hQ₁⟩
  have : Nonempty (Fin r → P) := ⟨Q₁⟩
  let f : (Fin r → P) → ℝ := fun Q => v (Matrix.of fun i j => a i (Q j)).det
  obtain ⟨Q₀, h_step_38679⟩ := Finite.exists_max f
  let M : Matrix (Fin r) (Fin r) E := Matrix.of fun i j => a i (Q₀ j)
  have hpos : 0 < v M.det := lt_of_lt_of_le (v.pos hQ₁) (h_step_38679 Q₁)
  have aux_sym_6395 : M.det ≠ 0 := v.pos_iff.mp hpos
  have hsup : (⨆ Q : Fin r → P, f Q) = v M.det :=
    le_antisymm (ciSup_le h_step_38679) (le_ciSup (Set.finite_range f).bddAbove Q₀)
  refine ⟨M⁻¹, ?_, ?_⟩
  · change v M⁻¹.det * (⨆ Q : Fin r → P, f Q) = 1
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, hsup]
    exact inv_mul_cancel₀ hpos.ne'
  · intro i y
    have key : ∑ j, M⁻¹ i j * a j y = (M⁻¹.mulVec fun j => a j y) i := rfl
    have hcol : M.updateCol i (fun j => a j y) =
        Matrix.of fun j k => a j (Function.update Q₀ i y k) := by
      ext j k
      by_cases h : k = i
      · subst h; simp
      · simp [h, M]
    rw [key, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
      Pi.smul_apply, Matrix.cramer_apply, hcol, smul_eq_mul, map_mul, Ring.inverse_eq_inv',
      map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact h_step_38679 (Function.update Q₀ i y)

end aux_sym_5167.AuxNs6225.aux_sym_3661
