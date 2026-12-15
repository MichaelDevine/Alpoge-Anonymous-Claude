import Proofs.CoreArithmetic.MatrixLinearNs1698CoreArithmeticEqPart3
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10 Ext)
open OptimalSubvarieties.ArtinGaloisNs1838 (MatrixLinearNs1146 abs_mem_lem_412 matrixDef_446 coreArithmeticDef_352 torusFourierDef ComplexAnalyticNs60 SmoothHypersurfaces)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem core_arithmetic_eq_lem_508 : IsMatrixLinearEqPred308 := by
  rintro ⟨fr, -, -, ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, -⟩, -, ⟨-, mvpoly_poly_eq_lem_1986, -⟩, -⟩ val_fld_146 card_prod_le_lem_40 - g₀ g₁ r
  have IsMatrixSumEqPred2 := fun {g} {T : ArtinGaloisNs1088 (g + r)} h => ((abelian_heights_eq_lem_2914 g r).1 T h).2.1
  have sg : ∀ T₀ ∈ absDef_574 g₀ r, ∀ T₁ ∈ absDef_574 g₁ r, matrix_det_ne_zero_of_lin_indep_lem_4 (tau_2 T₀) (tau_2 T₁) ∈ absDef_314 (g₀ + g₁) := fun T₀ h₀ T₁ h₁ =>
    matrix_linear_lt_lem_80 T₀ T₁ ▸ (((val_fld_146 g₀ r g₁ r).1 T₀ T₁).1.2 ⟨h₀, h₁⟩).2
  refine ⟨fun T₀ h₀ T₁ h₁ => ?_, fun T hT h => ?_⟩
  · obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := (abelian_heights_eq_lem_2914 _ r).2.1 _ (sg T₀ h₀ T₁ h₁)
      (convexMeasureDef_4 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * polynomial_rings_eq_lem_2610 T₀ + convexMeasureDef_4 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * polynomial_rings_eq_lem_2610 T₁) _ ((IsMatrixSumEqPred2 h₀).add (IsMatrixSumEqPred2 h₁))
    rw [← core_arithmetic_eq_lem_15662 h₀ h₁] at a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056
    have polynomial_rings_exists_lem_148 := (congrArg artinGaloisDef_132 a2).trans (core_arithmetic_eq_lem_22602 (τ₀ := tau_2 T₀) (τ₁ := tau_2 T₁) h₀.2 h₁.2)
    refine ⟨a1, polynomial_rings_exists_lem_148, a3, polynomial_rings_le_lem_1128, ?_, fun S hS => ?_, fun M o c => ?_, fun β D hβ hD => ?_⟩
    · have r1 : ∀ {m n : Type} (A B : Matrix m n ℝ), matrixMatrixDef_14 (A + B) = matrixMatrixDef_14 A + matrixMatrixDef_14 B := fun A B => by ext; simp [matrixMatrixDef_14]
      have r2 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : AbelianHeightsNs14 a ℝ), matrixMatrixDef_14 (up f A) = up f (matrixMatrixDef_14 A) := fun f => matrix_eq_lem_1210 ofRealHom
      have matrix_linear_le_lem_238 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : OptimalSubvarieties.MatrixLinearNs2262 a r ℝ), matrixMatrixDef_14 (convexMeasureDef_4 ℝ f * A) = convexMeasureDef_4 ℂ f * matrixMatrixDef_14 A := fun f A =>
        (Matrix.map_mul (f := ofRealHom)).trans (by rw [matrix_inj_abs_le_lem]; rfl)
      have matrix_linear_le_lem_1950 : OptimalSubvarieties.toC (IsConvexMeasureLtPred (g₀ + g₁) r) = linearRecurrenceDef 1 0 0 0 := (matrix_linear_eq_lem_10452 _ _ _ _ (Rat.castHom ℂ).toAddMonoidHom).trans (by simp)
      rw [(val_fld_1812 _ r _ a1).2.2.1, (val_fld_1812 _ r _ h₀).2.2.1, (val_fld_1812 _ r _ h₁).2.2.1, polynomial_rings_exists_lem_148, a3, polynomial_rings_le_lem_1128, core_arithmetic_eq_of_matrix_lem_600, sum_eq_lem_1586, core_arithmetic_eq_lem_22468, core_arithmetic_eq_lem_22468, matrix_linear_le_lem_1950,
        ArtinGaloisNs1838.matrix_linear_eq_lem_9472 (m1 := m1), ArtinGaloisNs1838.matrix_linear_eq_lem_9388 (m1 := m1), ArtinGaloisNs1838.polynomial_rings_mem_lem_640 (m1 := m1)]
      simp only [r1, r2, matrix_linear_le_lem_238]
      congr 1
      · simp
      · simp
      · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
      · module
    · obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (abelian_heights_eq_lem_2914 _ r).2.1 (tau_2 T₀) h₀.2 (polynomial_rings_eq_lem_2610 T₀) _ ((IsMatrixSumEqPred2 h₀).add hS)
      obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474, -⟩ := (abelian_heights_eq_lem_2914 _ r).2.1 (tau_2 T₁) h₁.2 (polynomial_rings_eq_lem_2610 T₁) _ ((IsMatrixSumEqPred2 h₁).add hS.neg)
      rw [((abelian_heights_eq_lem_2914 _ r).1 _ h₀).2.2.2, ((abelian_heights_eq_lem_2914 _ r).1 _ h₁).2.2.2, core_arithmetic_eq_lem_15662 c1 d1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, d2, d3, core_arithmetic_le_lem_3474, core_arithmetic_eq_lem_15662 h₀ h₁,
        add_add_add_comm, add_neg_cancel, add_zero]
    · rw [(((mvpoly_poly_eq_lem_1986 _ r).1 _ a1).2.2.2 M _).1, (((mvpoly_poly_eq_lem_1986 _ r).1 _ h₀).2.2.2 M _).1, (((mvpoly_poly_eq_lem_1986 _ r).1 _ h₁).2.2.2 M _).1, a2, polynomial_rings_le_lem_1128,
        ← (congrArg _ a3).trans (matrix_linear_eq_zero_lem_2 _ _).1, ← (congrArg _ a3).trans (matrix_linear_eq_zero_lem_2 _ _).2, matrix_eq_lem_200, matrix_eq_lem_200, mul_mul_mul_comm,
        ← B.artin_galois_eq_lem_10166, add_mulVec, dotProduct_add, add_div, convex_measure_eq_lem_120, convex_measure_eq_lem_120, convex_measure_eq_lem_120, core_arithmetic_le_lem_36, core_arithmetic_le_lem_36, core_arithmetic_le_lem_36, matrix_det_ne_zero_of_lin_indep_lem_4, card_prod_le_lem_40 _ _ (tau_2 T₀) h₀.2 (tau_2 T₁) h₁.2,
        mul_mul_mul_comm (ex _), ← B.artin_galois_eq_lem_10166, B.matrix_sum_eq_lem_172, B.matrix_sum_eq_lem_172, B.matrix_sum_eq_lem_172]
      congr 3
      simp [dotProduct, mulVec, Fin.sum_univ_add, B.coreArithmeticDef_42, B.IsCoreArithmeticLePred4]
      ring
    · obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((log_sum_prod_exists_lem g₁ r).1 ℚ).1 β).1 hβ
      have s1 := core_arithmetic_mem_lem_530 (a := g₀) hγ
      obtain ⟨c0, combinatoricsGraphDef_290, -⟩ := ((fr.hL2 g₁).2.2.2 γ hγ).2 (tau_2 T₁) h₁.2
      have polynomial_rings_prop_lem_1164 := ((abelian_heights_eq_lem_2914 _ r).2.1 (tau_2 T₁) h₁.2 (polynomial_rings_eq_lem_2610 T₁) _ (IsMatrixSumEqPred2 h₁)).2.2.2.2 γ hγ b c hc
      rw [((abelian_heights_eq_lem_2914 _ r).1 _ h₁).1] at polynomial_rings_prop_lem_1164
      obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (abelian_heights_eq_lem_2914 _ r).2.1 _ c0 (toR γ * polynomial_rings_eq_lem_2610 T₁ + submoduleMatrixMatrixDef_2 b) _ ((IsMatrixSumEqPred2 h₁).add (((hc.map (Rat.cast : ℚ → ℝ)).add
        ((ArtinGaloisNs1838.matrix_card_abs_le_lem_8 (m1 := m1) (v := submoduleMatrixMatrixDef_2 b) (v' := toR γ * polynomial_rings_eq_lem_2610 T₁)).smul (2 : ℝ)⁻¹)).map ofReal))
      refine ⟨combinatorics_graph_eq_lem_20 (polynomial_rings_exists_lem_116 g₀ γ) (convexMeasureDef_4 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) c,
        (((log_sum_prod_exists_lem _ r).1 ℚ).1 _).2 ⟨_, s1, _, c, hc, rfl⟩, ?_, ?_⟩
      · obtain ⟨CoreArithmeticNs646, X, x1, core_arithmetic_le_lem_5742⟩ := core_arithmetic_iff_of_matrix_lem_8.1 hD
        obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := (core_arithmetic_iff_of_matrix_lem_4 x1).1 core_arithmetic_le_lem_5742
        have core_arithmetic_le_lem_4728 : MatrixLinearNs1146 1 (convexMeasureDef_4 ℚ (Fin.natAdd g₀ : Fin g₁ → _)) := ArtinGaloisNs1838.matrix_lt_lem_138.sub' _ _
        have i0 : MatrixLinearNs1146 1 (convexMeasureDef_4 ℚ (Fin.castAdd g₁ : Fin g₀ → _)) := ArtinGaloisNs1838.matrix_lt_lem_138.sub' _ _
        have matrix_linear_mem_lem_1776 := (((i0.mul ArtinGaloisNs1838.matrix_lt_lem_138).mul i0.mvpoly_poly_eq_lem_4).smul D).add ((core_arithmetic_le_lem_4728.mul core_arithmetic_le_lem_1694).mul core_arithmetic_le_lem_4728.mvpoly_poly_eq_lem_4)
        have matrix_linear_ne_zero_lem_38 := core_arithmetic_le_lem_4728.mul y2
        have matrix_linear_mem_lem_616 := h_val_hyp_172.mul core_arithmetic_le_lem_4728.mvpoly_poly_eq_lem_4
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at matrix_linear_mem_lem_1776
        rw [Matrix.mul_smul] at matrix_linear_ne_zero_lem_38
        rw [Matrix.smul_mul] at matrix_linear_mem_lem_616
        refine core_arithmetic_iff_of_matrix_lem_8.2 ⟨CoreArithmeticNs646, X + (_ + (_ + _)), x1.trans (Nat.le_add_right _ _), (core_arithmetic_iff_of_matrix_lem_4 (x1.trans (Nat.le_add_right _ _))).2
          ⟨matrix_linear_mem_lem_1776.mono (le_add_left (Nat.le_add_right _ _)), matrix_linear_ne_zero_lem_38.mono (le_add_left (le_add_left (Nat.le_add_right _ _))),
            Eq.mp (congrArg (fun A => MatrixLinearNs1146 _ ((D : ℚ) • A)) ?_) (matrix_linear_mem_lem_616.mono (le_add_left (le_add_left (Nat.le_add_left _ _)))),
            Eq.mp (congrArg (fun A => MatrixLinearNs1146 _ ((D : ℚ) • (c - (2 : ℚ)⁻¹ • A))) ?_) (IsWittSubspaceLtPred50.mono (Nat.le_add_right _ _))⟩⟩
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), core_arithmetic_eq_lem_17628, polynomial_rings_exists_lem_116, up, up]
          simp only [Matrix.mul_assoc, (matrix_linear_eq_zero_lem_2 _ _).2, Matrix.neg_mul]
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), core_arithmetic_eq_lem_17628]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc _ᵀ (convexMeasureDef_4 _ _), core_arithmetic_eq_of_inj_lem_44 (Fin.natAdd_injective g₁ g₀), Matrix.one_mul]
      · have t1 : toR (polynomial_rings_exists_lem_116 g₀ γ) = up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ) :=
          (Matrix.map_add _ (map_add (Rat.castHom ℝ)) _ _).trans (by
            rw [matrix_eq_lem_1210, matrix_eq_lem_1210, Matrix.map_one _ (map_zero _) (map_one _)]; rfl)
        have t2 : submoduleMatrixMatrixDef_2 (convexMeasureDef_4 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) = convexMeasureDef_4 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * (0 : OptimalSubvarieties.MatrixLinearNs2262 g₀ r ℝ) + convexMeasureDef_4 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * submoduleMatrixMatrixDef_2 b :=
          (Matrix.map_mul (f := Rat.castHom ℝ)).trans (by rw [matrix_inj_abs_le_lem, Matrix.mul_zero, zero_add]; rfl)
        have matrix_linear_le_lem_2088 : IsUnit (toR γ).det := (Rat.castHom ℝ).map_det γ ▸ (SymplecticGroup.symplectic_det hγ).map (Rat.castHom ℝ)
        obtain ⟨d0, combinatorics_graph_eq_lem_3330, -⟩ := ((fr.hL2 _).2.2.2 _ s1).2 _ (sg T₀ h₀ T₁ h₁)
        have d1 := sg T₀ h₀ _ c1
        rw [polynomial_rings_le_lem_1056 _ s1 _ c hc, polynomial_rings_prop_lem_1164]
        erw [core_arithmetic_eq_lem_15662 h₀ c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634]
        rw [c2] at d1
        rw [t1, t2, core_arithmetic_eq_of_matrix_lem_600, sum_eq_lem_1586, ArtinGaloisNs1838.matrix_linear_eq_zero_lem_1576, (fr.val_fld_5668 _).2.1 d0 d1 (by
          rw [combinatorics_graph_eq_lem_3330, core_arithmetic_eq_lem_22602 (τ₀ := tau_2 T₀) (τ₁ := tau_2 T₁) h₀.2 h₁.2, core_arithmetic_eq_lem_22602 (τ₀ := tau_2 T₀) h₀.2 c0, combinatoricsGraphDef_290, t1,
            inv_eq_right_inv (B := up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ)⁻¹) (by
              rw [core_arithmetic_eq_lem_19914, mul_nonsing_inv _ matrix_linear_le_lem_2088, mul_one, core_arithmetic_eq_lem_9026]), core_arithmetic_eq_lem_19914, core_arithmetic_eq_lem_19914, one_mul, mul_one])]
        congr 1
        · simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.one_mul]; abel
        · rw [zero_add, add_assoc]; rfl
  · have e0 := core_arithmetic_eq_of_matrix_lem_58 (R := ℝ) (a := g₀) (b := g₁) 0 0 0 0 1 0 0 1
    rw [fromBlocks_zero, fromBlocks_one, tensor_liouville_eq_lem_944, zero_add, show matrix_det_ne_zero_of_lin_indep_lem_4 (0 : Matrix (Fin g₀) (Fin g₀) ℝ)
      (0 : Matrix (Fin g₁) (Fin g₁) ℝ) = 0 by simp [matrix_det_ne_zero_of_lin_indep_lem_4]] at e0
    rw [← e0, artinGaloisDef_132, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h
    have u : IsUnit ((tau_2 T).map im).det := hT.2.2.det_pos.ne'.isUnit
    have linear_recurrence_eq_lem_486 : (tau_2 T).map im * matrix_det_ne_zero_of_lin_indep_lem_4 0 1 = matrix_det_ne_zero_of_lin_indep_lem_4 0 1 * (tau_2 T).map im := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * matrix_det_ne_zero_of_lin_indep_lem_4 0 1) u, mul_assoc _ (matrix_det_ne_zero_of_lin_indep_lem_4 0 1), ← h.2.2.1, mul_nonsing_inv_cancel_left _ _ u]
    have linear_recurrence_eq_lem_500 : (tau_2 T).map re * matrix_det_ne_zero_of_lin_indep_lem_4 0 1 = matrix_det_ne_zero_of_lin_indep_lem_4 0 1 * (tau_2 T).map re := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * matrix_det_ne_zero_of_lin_indep_lem_4 0 1) u, mul_assoc _ (matrix_det_ne_zero_of_lin_indep_lem_4 0 1), ← h.2.2.1, ← mul_assoc, h.1, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ u]
    have linear_recurrence_eq_lem_320 : ∀ x y, tau_2 T (Fin.castAdd g₁ x) (Fin.natAdd g₀ y) = 0 := fun x y => Complex.ext
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, matrix_det_ne_zero_of_lin_indep_lem_4, Matrix.one_apply] using congrFun₂ linear_recurrence_eq_lem_500 (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, matrix_det_ne_zero_of_lin_indep_lem_4, Matrix.one_apply] using congrFun₂ linear_recurrence_eq_lem_486 (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
    have linear_recurrence_eq_lem_844 : ∀ x y, tau_2 T (Fin.natAdd g₀ y) (Fin.castAdd g₁ x) = 0 := fun x y => (hT.2.1.apply _ _).trans (linear_recurrence_eq_lem_320 x y)
    obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (abelian_heights_eq_lem_2914 _ r).2.1 ((tau_2 T).submatrix (Fin.castAdd g₁) (Fin.castAdd g₁))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.castAdd_injective _ _)⟩ ((convexMeasureDef_4 ℝ (Fin.castAdd g₁ : Fin g₀ → _))ᵀ * polynomial_rings_eq_lem_2610 T) _ (IsMatrixSumEqPred2 hT)
    obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474, -⟩ := (abelian_heights_eq_lem_2914 _ r).2.1 ((tau_2 T).submatrix (Fin.natAdd g₀) (Fin.natAdd g₀))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.natAdd_injective _ _)⟩ ((convexMeasureDef_4 ℝ (Fin.natAdd g₀ : Fin g₁ → _))ᵀ * polynomial_rings_eq_lem_2610 T) 0 isSymm_zero
    refine ⟨_, c1, _, d1, ?_⟩
    rw [core_arithmetic_eq_lem_15662 c1 d1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, d2, d3, core_arithmetic_le_lem_3474, ← split, add_zero, show matrix_det_ne_zero_of_lin_indep_lem_4 _ _ = tau_2 T from
      core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844]), ((abelian_heights_eq_lem_2914 _ r).1 _ hT).1]

end OptimalSubvarieties.MatrixLinearNs1698
