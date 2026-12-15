import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428MvpolyPolyTot
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs816
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

theorem complex_analytic_eq_lem_456 {g : ℕ} (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 ℝ γ⁻¹ * complexAnalyticDef_30 ℝ γ = 1 := by
  have h : ((γ⁻¹ * γ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) = 1 := by rw [inv_mul_cancel]; rfl
  have h2 : (((γ⁻¹ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) * (γ : AbelianHeightsNs14 g ℤ)).map (Int.castRingHom ℝ) = 1 := by
    rw [show ((γ⁻¹ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) * (γ : AbelianHeightsNs14 g ℤ) = ((γ⁻¹ * γ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) from rfl, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at h2
  exact h2

theorem matrix_abs_lt_lem_66 (g : ℕ) : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem matrix_eq_lem_2244 {g : ℕ} (γ : IsMultiplicativeSpectrumPoint g) : (complexAnalyticDef_30 ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * complexAnalyticDef_30 ℝ γ = Matrix.J (Fin g) ℝ := by
  have h : (γ : AbelianHeightsNs14 g ℤ)ᵀ * Matrix.J (Fin g) ℤ * (γ : AbelianHeightsNs14 g ℤ) = Matrix.J (Fin g) ℤ :=
    SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrArg (fun M : AbelianHeightsNs14 g ℤ => M.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h2
  rw [Matrix.transpose_map] at h2
  have matrix_eq_zero_lem_168 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := matrix_abs_lt_lem_66 g
  rw [matrix_eq_zero_lem_168] at h2
  exact h2

def mvpolyPolyMatrixDef_154 (g : ℕ) : PolynomialRingsNs1822 g → PolynomialRingsNs1822 g → MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ :=
  fun i j => ∑ k, MvPolynomial.C ((-Matrix.J (Fin g) ℝ) i k) * MvPolynomial.X (k, j)

theorem matrix_eq_lem_2248 {g : ℕ} (J : AbelianHeightsNs14 g ℝ) : mvpolyPolyMatrixDef_12 (mvpolyPolyMatrixDef_154 g) J = -Matrix.J (Fin g) ℝ * J := by
  ext i j
  simp [mvpolyPolyMatrixDef_12, mvpolyPolyMatrixDef_154, Matrix.mul_apply, map_sum]

theorem matrix_linear_mem_lem_2118 : IsMatrixLinearEqPred1760 := by
  intro u1 mvpolyPolyDef_950 prop_fld_68 prop_fld_1064 g
  have h_le_hyp_4674 : ∀ v ∈ ArtinGaloisNs2080 g, IsAbsExistsPred380 v * IsAbsExistsPred380 v = -1 := fun v core_arithmetic_eq_lem_15176 => (mvpolyPolyDef_950 g (sym v) core_arithmetic_eq_lem_15176).2.1.1
  have hpos : ∀ v ∈ ArtinGaloisNs2080 g, (-(Matrix.J (Fin g) ℝ * IsAbsExistsPred380 v)).PosDef := fun v core_arithmetic_eq_lem_15176 => (mvpolyPolyDef_950 g (sym v) core_arithmetic_eq_lem_15176).2.1.2.2
  refine ⟨⟨MvpolyPolyStruct122.mk (MonoidHom.mk (OneHom.mk (fun γ : IsMultiplicativeSpectrumPoint g => (γ : AbelianHeightsNs14 g ℤ)) rfl) fun _ _ => rfl) LinearMap.id
      (mvpolyPolyMatrixDef_154 g) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl, fun v => ?_⟩,
    ⟨MvpolyPolyStruct122.mk 1 0 (fun _ _ => 1) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · intro v core_arithmetic_eq_lem_15176
    rw [matrix_eq_lem_2248, neg_mul]
    exact hpos v core_arithmetic_eq_lem_15176
  · intro γ v core_arithmetic_eq_lem_15176
    change (complexAnalyticDef_30 ℝ γ)ᵀ * mvpolyPolyMatrixDef_12 (mvpolyPolyMatrixDef_154 g) (IsAbsExistsPred380 (complexAnalyticDef_36 γ v)) * complexAnalyticDef_30 ℝ γ = mvpolyPolyMatrixDef_12 (mvpolyPolyMatrixDef_154 g) (IsAbsExistsPred380 v)
    rw [matrix_eq_lem_2248, matrix_eq_lem_2248, ((prop_fld_68 g).2.2 γ).2 v core_arithmetic_eq_lem_15176]
    unfold complexAnalyticDef_136
    have e : (complexAnalyticDef_30 ℝ γ)ᵀ * (-Matrix.J (Fin g) ℝ * (complexAnalyticDef_30 ℝ γ * IsAbsExistsPred380 v * complexAnalyticDef_30 ℝ γ⁻¹)) * complexAnalyticDef_30 ℝ γ =
        -((complexAnalyticDef_30 ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * complexAnalyticDef_30 ℝ γ) * IsAbsExistsPred380 v * (complexAnalyticDef_30 ℝ γ⁻¹ * complexAnalyticDef_30 ℝ γ) := by noncomm_ring
    rw [e, matrix_eq_lem_2244, complex_analytic_eq_lem_456, mul_one]
  · intro v core_arithmetic_eq_lem_15176 w
    have hf : ∀ y, mvpolyPolyMatrixDef_12 (mvpolyPolyMatrixDef_154 g) (IsAbsExistsPred380 y) = -Matrix.J (Fin g) ℝ * IsAbsExistsPred380 y := fun y => matrix_eq_lem_2248 _
    simp only [hf]
    obtain ⟨-, hd⟩ := (u1 ℝ (complexAnalyticDef_90 g) (ArtinGaloisNs2080 g)).1 (PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g) (fun _ => -Matrix.J (Fin g) ℝ) IsAbsExistsPred380
      (fun i j => analyticOnNhd_const) (prop_fld_68 g).2.1
    rw [hd v core_arithmetic_eq_lem_15176 w, (prop_fld_1064 g v core_arithmetic_eq_lem_15176 w).1]
    have h0 : convexMeasureDef_96 ℝ (fun _ : complexAnalyticDef_90 g => -Matrix.J (Fin g) ℝ) v w = 0 := by
      ext i j
      simp [convexMeasureDef_96]
    rw [h0, zero_mul, zero_add]
    change -Matrix.J (Fin g) ℝ * convexMeasureDef_96 ℝ IsAbsExistsPred380 v w = -Matrix.J (Fin g) ℝ * IsAbsExistsPred380 v * -(IsAbsExistsPred380 v * convexMeasureDef_96 ℝ IsAbsExistsPred380 v w)
    have e : -Matrix.J (Fin g) ℝ * IsAbsExistsPred380 v * -(IsAbsExistsPred380 v * convexMeasureDef_96 ℝ IsAbsExistsPred380 v w) =
        Matrix.J (Fin g) ℝ * (IsAbsExistsPred380 v * IsAbsExistsPred380 v) * convexMeasureDef_96 ℝ IsAbsExistsPred380 v w := by noncomm_ring
    rw [e, h_le_hyp_4674 v core_arithmetic_eq_lem_15176]
    noncomm_ring
  · exact matrix_eq_lem_2248 _ |>.trans (neg_mul _ _)
  · intro v _
    have : mvpolyPolyMatrixDef_12 (g := g) (fun _ _ : Unit => (1 : MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ)) (IsAbsExistsPred380 v) = 1 := by
      ext i j
      simp [mvpolyPolyMatrixDef_12, Subsingleton.elim i j]
    rw [this]
    exact Matrix.PosDef.one
  · intro γ v _
    simp [mvpolyPolyMatrixDef_12]
  · intro v _ w
    simp [mvpolyPolyMatrixDef_12, convexMeasureDef_96] <;> rfl

end OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs816
