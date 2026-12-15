module
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois1484

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def matrixLinearDef_1214 (g : ℕ) (p : matrixDef_580 g) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 0

def matrixLinearDef_890 (v : ℝ × (matrixDef_580 g → ℝ)) : matrixDef_596 g → ℂ :=
  fun t => t.elim (exp (v.1 * I)) fun p => v.2 p + matrixLinearDef_1214 g p * I

theorem matrix_linear_mem_lem_1468 (v : ℝ × (matrixDef_580 g → ℝ)) : matrixLinearDef_890 v ∈ absDef_104 g := by
  change Siegel (IsMatrixSumLePred2 fun p => matrixLinearDef_890 v (some p))
  refine ⟨matrix_exists_lem_10 _, ?_⟩
  have h1 : (IsMatrixSumLePred2 fun p => matrixLinearDef_890 v (some p)).map Complex.im = 1 := by
    ext i j
    rw [Matrix.map_apply, matrix_linear_le_lem_1050]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [matrixLinearDef_890, matrixLinearDef_1214, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne]
    · simp only [le_refl, dite_true, matrixLinearDef_890, matrixLinearDef_1214, Option.elim, ite_true, Matrix.one_apply_eq]
      simp
      norm_num
    · simp [matrixLinearDef_890, matrixLinearDef_1214, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne']
  rw [h1]
  exact PosDef.one

def contSumDef_6 (M d : ℕ) (m : matrixDef_580 g → ℤ) (F : combinatoricsGraphDef_64 g) (v : ℝ × (matrixDef_580 g → ℝ)) : ℂ :=
  MatrixLinearNs2920.extend_2 F (matrixLinearDef_890 v) * exp (-(d * v.1 * I)) *
    exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + matrixLinearDef_1214 g p * I) / (M : ℂ) ^ 2))

private theorem cont_prop_lem_80 (M d : ℕ) (m : matrixDef_580 g → ℤ) (F : combinatoricsGraphDef_64 g) :
    Continuous (contSumDef_6 M d m F) := by
  have hP : Continuous (matrixLinearDef_890 (g := g)) := by
    refine continuous_pi fun t => ?_
    cases t with
    | none => exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    | some p => exact (Complex.continuous_ofReal.comp ((continuous_apply p).comp continuous_snd)).add continuous_const
  have hE : Continuous fun v => MatrixLinearNs2920.extend_2 F (matrixLinearDef_890 v) :=
    (MatrixLinearNs2920.matrix_linear_eq_lem_1984 F).continuousOn.comp_continuous hP matrix_linear_mem_lem_1468
  unfold contSumDef_6
  fun_prop

private theorem matrix_linear_eq_lem_7566 (M d : ℕ) (m : matrixDef_580 g → ℤ) (F G : combinatoricsGraphDef_64 g) (v) :
    contSumDef_6 M d m (F + G) v = contSumDef_6 M d m F v + contSumDef_6 M d m G v := by
  have h := MatrixLinearNs2920.matrix_linear_eq_lem_10724 (F + G) ⟨matrixLinearDef_890 v, matrix_linear_mem_lem_1468 v⟩
  simp only [contSumDef_6, h, MatrixLinearNs2920.matrix_linear_eq_lem_10724 F ⟨matrixLinearDef_890 v, matrix_linear_mem_lem_1468 v⟩,
    MatrixLinearNs2920.matrix_linear_eq_lem_10724 G ⟨matrixLinearDef_890 v, matrix_linear_mem_lem_1468 v⟩]
  change ((F : absDef_104 g → ℂ) _ + (G : absDef_104 g → ℂ) _) * _ * _ = _
  ring

private theorem matrix_linear_eq_lem_8844 (M d : ℕ) (m : matrixDef_580 g → ℤ) (c : ℂ) (F : combinatoricsGraphDef_64 g) (v) :
    contSumDef_6 M d m (c • F) v = c * contSumDef_6 M d m F v := by
  have h := MatrixLinearNs2920.matrix_linear_eq_lem_10724 (c • F) ⟨matrixLinearDef_890 v, matrix_linear_mem_lem_1468 v⟩
  simp only [contSumDef_6, h, MatrixLinearNs2920.matrix_linear_eq_lem_10724 F ⟨matrixLinearDef_890 v, matrix_linear_mem_lem_1468 v⟩]
  change (c * (F : absDef_104 g → ℂ) _) * _ * _ = _
  ring

def matrixLinearDef_1414 (M d : ℕ) (m : matrixDef_580 g → ℤ) : combinatoricsGraphDef_64 g →ₗ[ℂ] ℂ where
  toFun F := ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (matrixDef_580 g)) : ℝ) : ℂ)⁻¹ *
    ∫ v in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : matrixDef_580 g → ℝ) (fun _ => (M : ℝ) ^ 2),
      contSumDef_6 M d m F v
  map_add' F G := by
    have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : matrixDef_580 g → ℝ) (fun _ => (M : ℝ) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    simp only [matrix_linear_eq_lem_7566]
    rw [MeasureTheory.integral_add ((cont_prop_lem_80 M d m F).continuousOn.integrableOn_compact hK)
      ((cont_prop_lem_80 M d m G).continuousOn.integrableOn_compact hK), mul_add]
  map_smul' c F := by
    simp only [matrix_linear_eq_lem_8844, MeasureTheory.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end Arithmetic2.AbelianHeights
