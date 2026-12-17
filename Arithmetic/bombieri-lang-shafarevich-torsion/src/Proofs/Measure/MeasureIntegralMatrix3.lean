module
public import Proofs.IntermediateField.IntermediateFieldMatrixAlgHom2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def auxDef_10581 (g : ℕ) (p : auxDef_8359 g) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 0

def complexExpDef_14 (v : ℝ × (auxDef_8359 g → ℝ)) : optionDef_95 g → ℂ :=
  fun t => t.elim (exp (v.1 * I)) fun p => v.2 p + auxDef_10581 g p * I

theorem aux_mem_lem_1447 (v : ℝ × (auxDef_8359 g → ℝ)) : complexExpDef_14 v ∈ aux_sym_1936 g := by
  change AuxNs1421 (matrixComplexSumDef_14 fun p => complexExpDef_14 v (some p))
  refine ⟨of_complex_lem_51 _, ?_⟩
  have h1 : (matrixComplexSumDef_14 fun p => complexExpDef_14 v (some p)).map Complex.im = 1 := by
    ext i j
    rw [Matrix.map_apply, le_of_complex_lem_50]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [complexExpDef_14, auxDef_10581, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne]
    · simp only [le_refl, dite_true, complexExpDef_14, auxDef_10581, Option.elim, ite_true, Matrix.one_apply_eq]
      simp
      norm_num
    · simp [complexExpDef_14, auxDef_10581, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne']
  rw [h1]
  exact PosDef.one

def complexExpSumDef_3 (M d : ℕ) (m : auxDef_8359 g → ℤ) (F : aux_sym_765 g) (v : ℝ × (auxDef_8359 g → ℝ)) : ℂ :=
  AuxNs6910.aux_sym_383 F (complexExpDef_14 v) * exp (-(d * v.1 * I)) *
    exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + auxDef_10581 g p * I) / (M : ℂ) ^ 2))

private theorem continuous_lem_187 (M d : ℕ) (m : auxDef_8359 g → ℤ) (F : aux_sym_765 g) :
    Continuous (complexExpSumDef_3 M d m F) := by
  have hP : Continuous (complexExpDef_14 (g := g)) := by
    refine continuous_pi fun t => ?_
    cases t with
    | none => exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    | some p => exact (Complex.continuous_ofReal.comp ((continuous_apply p).comp continuous_snd)).add continuous_const
  have hE : Continuous fun v => AuxNs6910.aux_sym_383 F (complexExpDef_14 v) :=
    (AuxNs6910.complex_lem_50 F).continuousOn.comp_continuous hP aux_mem_lem_1447
  unfold complexExpSumDef_3
  fun_prop

private theorem aux_eq_lem_8828 (M d : ℕ) (m : auxDef_8359 g → ℤ) (F G : aux_sym_765 g) (v) :
    complexExpSumDef_3 M d m (F + G) v = complexExpSumDef_3 M d m F v + complexExpSumDef_3 M d m G v := by
  have h := AuxNs6910.aux_eq_lem_12587 (F + G) ⟨complexExpDef_14 v, aux_mem_lem_1447 v⟩
  simp only [complexExpSumDef_3, h, AuxNs6910.aux_eq_lem_12587 F ⟨complexExpDef_14 v, aux_mem_lem_1447 v⟩,
    AuxNs6910.aux_eq_lem_12587 G ⟨complexExpDef_14 v, aux_mem_lem_1447 v⟩]
  change ((F : aux_sym_1936 g → ℂ) _ + (G : aux_sym_1936 g → ℂ) _) * _ * _ = _
  ring

private theorem eq_of_complex_lem_671 (M d : ℕ) (m : auxDef_8359 g → ℤ) (c : ℂ) (F : aux_sym_765 g) (v) :
    complexExpSumDef_3 M d m (c • F) v = c * complexExpSumDef_3 M d m F v := by
  have h := AuxNs6910.aux_eq_lem_12587 (c • F) ⟨complexExpDef_14 v, aux_mem_lem_1447 v⟩
  simp only [complexExpSumDef_3, h, AuxNs6910.aux_eq_lem_12587 F ⟨complexExpDef_14 v, aux_mem_lem_1447 v⟩]
  change (c * (F : aux_sym_1936 g → ℂ) _) * _ * _ = _
  ring

def measureIntegralLinearMapDef (M d : ℕ) (m : auxDef_8359 g → ℤ) : aux_sym_765 g →ₗ[ℂ] ℂ where
  toFun F := ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (auxDef_8359 g)) : ℝ) : ℂ)⁻¹ *
    ∫ v in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : auxDef_8359 g → ℝ) (fun _ => (M : ℝ) ^ 2),
      complexExpSumDef_3 M d m F v
  map_add' F G := by
    have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : auxDef_8359 g → ℝ) (fun _ => (M : ℝ) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    simp only [aux_eq_lem_8828]
    rw [MeasureTheory.integral_add ((continuous_lem_187 M d m F).continuousOn.integrableOn_compact hK)
      ((continuous_lem_187 M d m G).continuousOn.integrableOn_compact hK), mul_add]
  map_smul' c F := by
    simp only [eq_of_complex_lem_671, MeasureTheory.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end aux_sym_5167.aux_sym_6953
