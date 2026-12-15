import Proofs.MatrixLinear.ESumEqPred54

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.E
open Matrix PureShimura PureShimura.L MixedShimura PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 Filter
open MixedShimura.S hiding matrix_linear_mem_of_finrank_submodule_lem MatrixLinearNs2040
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs410 IsArtinGaloisEqPred1018 MatrixLinearNs44 diff_deriv_eq_lem IsArtinGaloisLePred46)
variable {s : Sc} {n m g r i j l R : ℕ} {D : SchemesCurvesNs262 n}

theorem matrix_linear_exists_lem_1498 [u : PolynomialRingsNs1906 s D.L 0] [LinearRecurrenceNs138 ℚ s D.w 0] : ∃ (m : ℕ) (L' : MatrixMatrixSumStruct m), ∃ α β, MatrixLinearNs42 D L' α β ∧ PolynomialRingsNs1906 s L' 60 ∧ LinearRecurrenceNs138 ℚ s α 60 := by
  have := u.dim
  obtain ⟨M, _, hM⟩ : ∃ M : Matrix (Fin n × Fin n) (Fin n) ℚ, LinearRecurrenceNs138 ℚ s M 11 ∧ ∀ x, M *ᵥ x = 0 ↔ CoreArithmeticNs20 D ℚ * ad D.L ℚ x = 0 :=
    ⟨of fun p k => (CoreArithmeticNs20 D ℚ * (D.L.c k).map (Int.cast : ℤ → ℚ)) p.1 p.2, ⟨core_arithmetic_le_lem s _⟩, fun x => by
      simp [funext_iff, ← Matrix.ext_iff, ad, Matrix.mul_sum, Matrix.sum_apply, mulVec, dotProduct, mul_comm (x _)]⟩
  obtain ⟨m, l, p, d, a⟩ := polynomial_rings_eq_lem_4394 M
  have : CoreArithmeticNs1070 s m 0 := ⟨l.trans (absDef s _ 0)⟩
  have : LinearRecurrenceNs138 ℚ s (M.submatrix p id) 11 := ⟨core_arithmetic_le_lem s _⟩
  replace a := fun x => (a x).trans (hM x)
  generalize M.submatrix p id = α at *
  obtain ⟨β, _, b⟩ : ∃ β : Matrix (Fin n) (Fin m) ℚ, LinearRecurrenceNs138 ℚ s β 22 ∧ α * β = 1 :=
    have : LinearRecurrenceNs138 ℚ s (α * αᵀ) 13 := ⟨core_arithmetic_le_lem s _⟩
    ⟨αᵀ * (α * αᵀ)⁻¹, ⟨core_arithmetic_le_lem s _⟩, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ d]⟩
  choose c hc using fun i j k => den CoreArithmeticNs186.norm_le_lem_130 (polynomial_rings_exists_lem_10 s 31 (q := (α * ad D.L ℚ (β *ᵥ Pi.single i 1) * β) j k))
  have MatrixLinearNs996 : ((s.convex_measure_le_lem_54 31).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : LinearRecurrenceNs138 ℚ s ((s.convex_measure_le_lem_54 31).factorial : ℚ) 33 := inferInstance
  generalize ((s.convex_measure_le_lem_54 31).factorial : ℚ) = N at *
  have b' : (N⁻¹ • α) * (N • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ MatrixLinearNs996, b]
  have a' : ∀ x, (N⁻¹ • α) *ᵥ x = 0 ↔ _ := fun x => by rw [smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero MatrixLinearNs996), a]
  obtain ⟨L', q⟩ := coeff_nat_deg_lt_lem_4 (L := D.L) b' (fun x y h => by
    rw [a'] at h ⊢
    rw [matrix_linear_eq_lem_4996, mul_sub, ← mul_assoc, ← mul_assoc, h, ← matrix_linear_eq_zero_lem_884, mul_assoc _ _ (ad _ _ y), h]; simp) (fun i => of (c i)) fun i => by
      rw [smul_mulVec, matrix_linear_eq_zero_lem_1314, Matrix.smul_mul, Matrix.mul_smul α, inv_smul_smul₀ MatrixLinearNs996, Matrix.mul_smul]
      exact Matrix.ext (hc i)
  refine ⟨m, L', _, CoreArithmeticNs20 D ℚ * (N • β), ⟨by rw [← Matrix.mul_assoc, absDef_20 fun x => (a' x).2, b'], by rw [← Matrix.mul_assoc, matrix_linear_eq_lem_8814], a', q⟩,
    ⟨absDef s _ _, fun i j k => abs_exists_lem_156 CoreArithmeticNs186.norm_le_lem_130 ?_⟩, ⟨core_arithmetic_le_lem s _⟩⟩
  have := polynomial_rings_exists_lem_10 s 60 (q := (N⁻¹ • α * ad D.L ℚ ((N • β) *ᵥ Pi.single i 1) * N • β) j k)
  rw [q, mulVec_mulVec, Matrix.mul_assoc, b', one_mulVec, Matrix.mul_one] at this
  simpa [ad, Pi.single_apply] using this
variable (B : ContainsSpecialLinear R) [u : PolynomialRingsNs1906 (coreArithmeticDef_2880 B) D.L 0] [LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 B) D.w 0] {y : IsPolynomialRingsEqPred490 n ℝ} (h : ConvexMeasureNs26 D y)
include h
theorem matrix_linear_eq_lem_762 {L' : MatrixMatrixSumStruct m} {α β} (a : MatrixLinearNs42 D L' α β) [LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 B) α 0] [LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 B) (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y) 0] : IsArtinGaloisEqPred1018 ℝ (A 60 R) y := by
  have := u.dim
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 B
  have d : ∃ k ≤ 50, CoreArithmeticNs2824 IsArtinGaloisLePred46 (coreArithmeticDef_2880 B) (fun _ (p : IsPolynomialRingsEqPred490 n ℝ × Unit) => ConvexMeasureNs26 D p.1 ∧ mvpolyPolyMvpolyDef_106 ℝ α *ᵥ p.1 = mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y) k := by
    unfold MixedShimura.ConvexMeasureNs26
    refine ⟨_, ?_, inferInstance⟩
    decide
  obtain ⟨k, l, d⟩ := d
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) (diff_deriv_eq_lem ℝ (IsPolynomialRingsEqPred490 n ℝ)) 55 := ⟨absDef _ _ _⟩
  refine (coeff_nat_deg_sum_iff_lem CoreArithmeticNs186.core_arithmetic_eq_lem_9448 CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36 B (d.comp _ _ _ (h' := subsetEqualIndicator d.c)).up ⟨h, rfl⟩ ?_).al
  have f : ∀ x, Continuous fun z => (1 + ad D.L ℝ (z - x) ^ 2).det := fun x => (continuous_const.add
    (((matrixDef_478 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_sub_right x)).pow 2)).matrix_det
  obtain ⟨t, -, c, e⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => {x})
    (s := {z | ConvexMeasureNs26 D z ∧ mvpolyPolyMvpolyDef_106 ℝ α *ᵥ z = mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y}) fun x m => eventually_nhdsWithin_iff.2
      (((f x).continuousAt.eventually_ne (y := 0) (by simp [sum_eq_zero_lem_176])).mono fun z o m' => by
      have q : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ (z - x) = 0 := by rw [mulVec_sub, m.2, m'.2, sub_self]
      have e : ad D.L ℝ (z - x) = 0 := ((isUnit_iff_isUnit_det _).2 o.isUnit).mul_left_eq_zero.1 (by
        linear_combination (norm := noncomm_ring) a.convexMeasureDef_696 m'.1 m.1 q)
      exact sub_eq_zero.1 (a.submoduleDef_248 h (sub_mem (S := Submodule ℝ _) m'.1.1 m.1.1) q (by simp [matrix_linear_eq_lem_12614, e]) (by simp [matrix_linear_eq_lem_12614, e])))
  exact c.mono (e.trans (Set.biUnion_of_singleton t).le)
theorem matrix_linear_eq_lem_9862 [LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 B) y 0] : ∃ r ≤ n + 1, ∃ χ : Fin r → IsPolynomialRingsEqPred490 n ℚ, (∀ j, S.MatrixLinearNs2040 D y (matrix_det_eq_lem_2 ℝ (χ j))) ∧ CoreArithmeticNs82 D χ ∧ IsArtinGaloisEqPred1018 ℚ (A 45 R) χ := by
  have := u.dim
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 B
  obtain w | w := normSumDef_16 h
  · exact ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩, fun j => j.1.elim0⟩
  obtain ⟨χ, c, p⟩ := CoreArithmeticNs186.val_lt_lem_294 (Fin n) _ (S.MatrixLinearNs2040 D y) ((coreArithmeticDef_2880 B).abs_lt_lem_418 30) (absDef _ _ _) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 B) 30 (S := fun _ χ =>
    ∀ v ∈ matrixLinearDef_1292 D.L D.w ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v))
    ⟨_, mem_interior_iff_mem_nhds.2 (matrix_linear_eventually_lem_74 fun u q => (h.2.2.1.choose_spec u q).2)⟩
  rw [show A 5 ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 30) = (coreArithmeticDef_2880 B).convex_measure_le_lem_54 35 from core_arithmetic_le_lem_2860 5 30 R] at c p
  have : LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 B) χ 35 := ⟨fun y => c y.1⟩
  have MatrixLinearNs996 : 0 < (coreArithmeticDef_2880 B).convex_measure_le_lem_54 35 := P.IsCoreArithmeticEqPred2 ((coreArithmeticDef_2880 B).abs_lt_lem_418 _)
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 35) 35 := inferInstance
  generalize (coreArithmeticDef_2880 B).convex_measure_le_lem_54 35 = N at *
  refine ⟨n + 1, le_rfl, Fin.cons χ fun i => χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1, Fin.cases (p _ ((dist_self _).trans_le (by positivity)))
    fun i => p _ ((dist_pi_le_iff (by positivity)).2 fun j => ?a), .inr ⟨n.succ_ne_zero, w, N, fun i => ⟨i.succ, 0, fun x => ?b⟩⟩,
    fun ⟨j, z⟩ => Fin.cases (polynomial_rings_exists_lem_10 (coreArithmeticDef_2880 B) 45 (q := χ z.1)) (fun i => polynomial_rings_exists_lem_10 (coreArithmeticDef_2880 B) 45 (q := (χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1 : IsPolynomialRingsEqPred490 n ℚ) z.1)) j⟩
  case a =>
    by_cases e : j = i <;> simp [MixedShimura.matrix_det_eq_lem_2, e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    field_simp; ring
end MixedShimuraBounds.E
