import Proofs.MatrixLinear.MatrixLinearNs748MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open MatrixLinearNs790 (artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 MatrixLinearNs2040 Std InjTypeclass)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem submodule_eq_lem_260 (m1 : IsMatrixLinearIffPred110) (T : ArtinGaloisNs1088 (g + r)) : tensorLiouvilleDef_70 ⊥ T = OptimalSubvarieties.submoduleDef_14 T := sup_eq_left.2 fun A hA => by
  obtain ⟨_, rfl, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
  have := ((m1 g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simp only [one_smul, add_zero, mul_zero, add_eq_left] at this
  exact this ▸ zero_mem _

theorem matrix_linear_eq_lem_2082 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (h : s.IsSymm) : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 v s) :=
  (((log_sum_prod_exists_lem g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, h, rfl⟩

theorem matrix_linear_eq_lem_12416 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (h : s.IsSymm) (t : ℚ) {a} (w S) (ha : PolynomialRingsNs660 a) :
    combinatorics_graph_eq_lem_20 1 v s * linearRecurrenceDef t a w S * (combinatorics_graph_eq_lem_20 1 v s)⁻¹ = linearRecurrenceDef t a (w - a * v + t • v) (S + matrixLinearDef_962 v w - (2 : ℚ)⁻¹ • matrixLinearDef_962 v (a * v) + (2 * t) • s) := by
  rw [(((log_sum_prod_exists_lem g r).1 ℚ).2.2 1 (one_mem _) v s).2.2 t a w S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (matrix_linear_eq_lem_2082 log_sum_prod_exists_lem v h).1)]
  simp

theorem matrix_linear_mem_lem_1438 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (sqrtNormIntegralDef : ArtinGaloisNs94) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm)
    (hT : artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v s) T ∈ absDef_574 g r) : tau_2 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v s) T) = tau_2 T ∧ polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v s) T) = polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 v ∧
      matrixLinearDef_1370 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v s) T) = idealDef_4 T v + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s) := by
  obtain ⟨a1, a2, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T h
  have e := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) h.2 (polynomial_rings_eq_lem_2610 T) _ a2).2.2.2.2 1 (one_mem _) v s hs
  rw [show IsConvexMeasureExistsPred2 _ (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T) = T from a1, ((sqrtNormIntegralDef g).2.2.1 _).1, show toR (1 : AbelianHeightsNs14 g ℚ) = 1 from map_one MatrixLinearNs790.matrixDef_730,
    Matrix.one_mul, show matrixLinearDef_1370 T + matrixMatrixDef_14 _ = idealDef_4 T v + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s) by
      rw [idealDef_4, add_assoc, add_comm (submoduleMatrixMatrixDef_2 s)]
      exact congrArg _ (Matrix.map_add _ ofReal_add _ _)] at e
  have := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) h.2 (polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 v) (idealDef_4 T v + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s)) ((a2.add (IsSymm.map (IsSymm.smul (by
    simp [IsSymm, matrixLinearDef_962, Matrix.mul_assoc, sub_eq_neg_add, add_comm]) _) _)).add ((hs.map _).map _))
  rw [e]
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem matrix_linear_exists_of_zmod_lem (x : Ext) : IsMatrixLinearMemPred34 := by
  obtain ⟨f, -, -, ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138⟩, -⟩ := x
  intro g r T hT v₀ U s₀ L mU matrixLinearDef_444
  have val_lt_lem_128 : ∀ T ∈ absDef_574 g r, ∀ v s, s.IsSymm → artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v s) T ∈ absDef_574 g r ∧
      CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 v s) (OptimalSubvarieties.submoduleDef_14 T) (OptimalSubvarieties.submoduleDef_14 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v s) T)) := fun T h v s hs =>
    ⟨((val_fld_1812 g r T h).2.2.2 _ (matrix_linear_eq_lem_2082 log_sum_prod_exists_lem v hs)).1, by simpa only [submodule_eq_lem_260 m1] using (val_fld_2816 g r _ (matrix_linear_eq_lem_2082 log_sum_prod_exists_lem v hs)).2.2.1 ⊥ T h⟩
  obtain ⟨h0, c0⟩ := val_lt_lem_128 T hT v₀ s₀ matrixLinearDef_444.1
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_mem_lem_1438 abelian_heights_eq_lem_2914 f.hL2 hT v₀ matrixLinearDef_444.1 h0
  generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) T = T₀ at h0 c0 e1 e2 matrix_linear_eq_lem_9940
  have am := ((f.val_fld_1586 g).2.2.2.2 (tau_2 T) hT.2).1
  have det_eq_lem_342 : CoreArithmeticNs1322 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) U L := ⟨am.2.1, matrixLinearDef_444.2.1, mU.1, matrixLinearDef_444.2.2.1⟩
  refine le_antisymm (((val_fld_5106 g r).2.2 T₀ h0).2.1 _ ((((val_fld_4138 g r T₀ h0).2.1 _ _ _ det_eq_lem_342).1.2
    ⟨e1 ▸ am, e2 ▸ mU.2.1, matrix_linear_eq_lem_9940 ▸ matrixLinearDef_444.2.2.2.1⟩).2.2)) ?_ ▸ c0
  obtain ⟨v₁, s₁, IsMatrixSumEqPred2, hw⟩ := (val_fld_4138 g r T₀ h0).1
  obtain ⟨h1, c1⟩ := val_lt_lem_128 T₀ h0 v₁ s₁ IsMatrixSumEqPred2
  obtain ⟨d1, d2, d3⟩ := matrix_linear_mem_lem_1438 abelian_heights_eq_lem_2914 f.hL2 h0 v₁ IsMatrixSumEqPred2 h1
  generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₁ s₁) T₀ = T₁ at h1 c1 d1 d2 d3 hw
  have a1 := ((val_fld_5106 g r).2.2 T₁ h1).1
  obtain ⟨t1, -, witt_subspace_eq_lem_336, -⟩ := (val_fld_4138 g r T₁ h1).2.2.1 _ a1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace witt_subspace_eq_lem_336 := witt_subspace_eq_lem_336 hw
  rw [(val_fld_4138 g r T₁ h1).2.2.2 hw, d1, e1] at t1 witt_subspace_eq_lem_336
  generalize submoduleAbsDef_2 (OptimalSubvarieties.submoduleDef_14 T₁) = U₁ at t1 witt_subspace_eq_lem_336
  generalize core_arithmetic_eq_lem_192 (OptimalSubvarieties.submoduleDef_14 T₁) = L₁ at t1 witt_subspace_eq_lem_336
  rw [witt_subspace_eq_lem_336] at a1 c1
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ((val_fld_4138 g r T₁ h1).2.1 _ _ _ t1).1.1 a1
  rw [d2, e2] at mvpoly_poly_eq_lem_1986
  have h_eq_hyp_106 : U ≤ U₁ := matrix_linear_le_of_submodule_lem_68 f (τ := tau_2 T) hT.2 mU t1.2.2.1 (v₁ := v₀ + v₁) (by
    rwa [show submoduleMatrixMatrixDef_2 (v₀ + v₁) = submoduleMatrixMatrixDef_2 v₀ + submoduleMatrixMatrixDef_2 v₁ from Matrix.map_add _ Rat.cast_add _ _, ← add_assoc])
  have u0 := Submodule.span_mono (Set.image_mono h_eq_hyp_106) mU.2.1
  have u1 : v₁ ∈ U₁ := submodule_matrix_le_lem_4 (K := ℝ) ((Submodule.add_mem_iff_right _ u0).1 mvpoly_poly_eq_lem_1986)
  rw [d3, idealDef_4, add_right_comm, Submodule.add_mem_iff_left _ (submodule_mem_lem_262 (Submodule.smul_mem _ _
    (matrix_linear_mem_of_submodule_lem_56 (t1.2.2.2 _ u1) (e2 ▸ u0)))), matrix_linear_eq_lem_9940] at polynomial_rings_eq_lem_4406
  have lL : L ≤ L₁ := matrix_linear_le_of_submodule_lem_86 matrixLinearDef_444 t1.2.1 (fun w hw w' hw' => t1.2.2.2 _ (h_eq_hyp_106 hw) _ (h_eq_hyp_106 hw')) (s₁ := s₀ + s₁) (by
    rwa [show matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (s₀ + s₁)) = matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s₀) + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s₁) from Matrix.map_add _ (Rat.cast_add (α := ℂ)) _ _, ← add_assoc])
  have core_arithmetic_eq_lem_20322 : s₁ ∈ L₁ := submodule_matrix_le_lem_4 (K := ℂ) ((Submodule.add_mem_iff_right _
    (Submodule.span_mono (Set.image_mono lL) matrixLinearDef_444.2.2.2.1)).1 polynomial_rings_eq_lem_4406)
  intro A hA
  obtain ⟨c, -, a, ha, w, hw, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ det_eq_lem_342).1 A).1 hA
  rw [c1, matrix_linear_eq_lem_12416 log_sum_prod_exists_lem _ IsMatrixSumEqPred2 _ _ _ (det_eq_lem_342.1 a ha)]
  exact (((m1 g r).2.2.2 _ _ _ _ t1).1 _).2 ⟨c, by simp, a, ha, _, add_mem (sub_mem (h_eq_hyp_106 hw) (t1.2.2.1 a ha _ u1))
    (U₁.smul_mem _ u1), _, add_mem (sub_mem (add_mem (lL hS) (t1.2.2.2 _ u1 _ (h_eq_hyp_106 hw)))
      (L₁.smul_mem _ (t1.2.2.2 _ u1 _ (t1.2.2.1 a ha _ u1)))) (L₁.smul_mem _ core_arithmetic_eq_lem_20322), rfl⟩

end OptimalSubvarieties.MatrixLinearNs748
