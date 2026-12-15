import Proofs.MatrixLinear.SPolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.S.SchemesCurvesNs948
open Matrix Complex PureShimura PureShimura.L Set Topology
variable {n d : ℕ} {D : SchemesCurvesNs262 n} {ξ ν μ μ₀ : IsPolynomialRingsEqPred490 n ℂ} {X : Matrix (Fin d) (Fin n) ℂ}

theorem deriv_mem_lem_10 (x : IsPolynomialRingsEqPred490 n ℂ) : ad D.L ℂ x *ᵥ x = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • matrix_eq_lem_1910 (L := D.L) x x
theorem abs_ne_zero_lem_140 {M : CoreArithmeticNs1920 n ℂ} (h : X * M = -X) : X * coreArithmeticDef_2384 M = X := by
  rw [coreArithmeticDef_2384, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.neg_mul, h]; module
theorem matrix_le_lem_204 (h : X * ad D.L ℂ μ = -X) (t : SchemesCurvesNs116 D μ₀ ξ μ) : X *ᵥ (μ₀ + ξ) = 0 := by
  have a := congrArg (X *ᵥ ·) t
  have b := congrArg (X *ᵥ ·) (deriv_mem_lem_10 (D := D) μ)
  simp only [mulVec_mulVec, h, neg_mulVec, mulVec_zero, mulVec_sub X] at a b
  linear_combination (norm := module) (2⁻¹ : ℂ) • a - b
theorem det_le_lem_16 (c : μ ∈ matrix_linear_nonempty_lem_12 D) (h : X * ad D.L ℂ μ = -X) (e : ad D.L ℂ μ *ᵥ ν = ν) : X * ad D.L ℂ ν = 0 := by
  rw [← abs_ne_zero_lem_140 h, Matrix.mul_assoc, matrix_linear_eq_zero_lem_228 (polyDef_8 c) e, Matrix.mul_zero]
theorem sum_eq_lem_20 (c₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (c : μ ∈ matrix_linear_nonempty_lem_12 D) (e : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (t : SchemesCurvesNs116 D μ₀ ξ μ) :
    X * ad D.L ℂ μ = -X ↔ X * e2 D ξ * ad D.L ℂ μ₀ = -(X * e2 D ξ) := by
  obtain ⟨a, b⟩ := matrix_linear_eq_lem_6778 (matrix_linear_eq_zero_lem_1652 (polyDef_8 c₀) e).2
  have m : e2 D ξ *ᵥ μ₀ = μ₀ + ξ := by
    simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, matrix_eq_lem_1910 ξ μ₀, e, neg_neg, deriv_mem_lem_10, smul_zero, add_zero]
  have s : ad D.L ℂ μ = ad D.L ℂ (μ₀ + ξ) + ad D.L ℂ (μ - (μ₀ + ξ)) := by rw [← matrix_linear_eq_lem_7480, add_sub_cancel]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := det_le_lem_16 c h t
    rw [s, Matrix.mul_add, this, add_zero] at h
    rw [Matrix.mul_assoc, a, m, ← Matrix.mul_assoc, h, Matrix.neg_mul]
  · obtain ⟨p, q⟩ : ∃ p, e2 D ξ *ᵥ p = μ - (μ₀ + ξ) := ⟨e2 D (-ξ) *ᵥ _, by rw [mulVec_mulVec, b, one_mulVec]⟩
    rw [SchemesCurvesNs116, s, add_mulVec, deriv_mem_lem_10, add_zero, ← q, ← m, ← a.matrix_linear_le_of_matrix_lem_2] at t
    have := det_le_lem_16 c₀ h (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ b) t)
    rw [s, ← q, ← m, a.matrix_linear_eq_lem_11628 b, a.matrix_linear_eq_lem_11628 b, Matrix.mul_add]
    simp only [← Matrix.mul_assoc]
    rw [h, this, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc, b, Matrix.mul_one]
theorem computable_abs_exists_lem {P : CoreArithmeticNs1920 n ℂ} {K : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (r : Module.finrank ℂ K = d) (h : ∀ v, P *ᵥ v ∈ K) (k : ∀ v ∈ K, P *ᵥ v = v) :
    ∃ (A : Matrix (Fin n) (Fin d) ℂ) (Y : Matrix (Fin d) (Fin n) ℂ), A * Y = P ∧ Y * A = 1 :=
  let ε := LinearEquiv.ofFinrankEq K (IsPolynomialRingsEqPred490 d ℂ) (r.trans (Module.finrank_fin_fun ℂ).symm)
  ⟨LinearMap.toMatrix' (K.subtype ∘ₗ ε.symm.toLinearMap), LinearMap.toMatrix' (ε.toLinearMap ∘ₗ P.mulVecLin.codRestrict K h),
    matrix_eq_lem_776 fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact congrArg Subtype.val (ε.symm_apply_apply _), matrix_eq_lem_776 fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
      exact (congrArg ε (Subtype.ext (k _ (ε.symm v).2))).trans (ε.apply_symm_apply v)⟩
theorem matrix_linear_eq_lem_6810 (x) : AnalyticAt ℝ X.mulVec x := ((LinearMap.toContinuousLinearMap X.mulVecLin).analyticAt x).restrictScalars
theorem submoduleDef_184 {M : CoreArithmeticNs1920 n ℂ} : Mᵀ * Xᵀ = -Xᵀ ↔ X * M = -X := by rw [← transpose_mul, ← transpose_neg, transpose_inj]
theorem ArtinGaloisStruct12 (h : μ₀ ∈ matrix_linear_nonempty_lem_12 D) : ∃ g g' y₀, ConvexMeasureNs26 D y₀ ∧ MatrixLinearNs2814 D.L g ∧ g * g' = 1 ∧ μ₀ = g *ᵥ m₀ D y₀ ∧
    g.mulVec '' {μ | ∃ y ∈ LinearRecurrenceNatNs8 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = mvpolyPolyMvpolyDef_246 D y v s} = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := by
  obtain ⟨y, v, s, h, core_arithmetic_eq_lem_15176, hs, e⟩ := h
  obtain rfl : μ₀ = mvpolyPolyMvpolyDef_246 D y v s := e
  obtain ⟨a, b, c⟩ := matrix_linear_eq_lem_13214 (y := y) core_arithmetic_eq_lem_15176 hs
  refine ⟨_, _, y, h, a, b, c, Subset.antisymm ?_ fun μ q => ⟨(e2 D (-mvpoly_poly_eq_lem_10 v) * e2 D (-s)) *ᵥ μ, (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).1 ?_, by rw [mulVec_mulVec, b, one_mulVec]⟩⟩
  · rintro _ ⟨μ, q, rfl⟩
    rw [← mulVec_mulVec, matrix_linear_eq_lem_12188 hs, ← matrix_eq_zero_lem_270]
    exact matrix_linear_mem_lem_1716 h core_arithmetic_eq_lem_15176 hs hs (matrix_linear_mem_lem_2376 (matrix_linear_mem_lem_2808 h core_arithmetic_eq_lem_15176 hs core_arithmetic_eq_lem_15176) ((matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).2 q))
  · rw [← mulVec_mulVec, matrix_linear_eq_lem_12188 ((G D ℂ 2).neg_mem hs), ← matrix_linear_eq_zero_lem_1172, ← matrix_eq_zero_lem_270]
    exact matrix_linear_mem_lem_2376 (matrix_linear_mem_lem_2808 h core_arithmetic_eq_lem_15176 hs ((G D ℝ 1).neg_mem core_arithmetic_eq_lem_15176)) (matrix_linear_mem_lem_1716 h core_arithmetic_eq_lem_15176 hs ((G D ℂ 2).neg_mem hs) q)

theorem matrix_linear_mem_lem_714 : IsSubmoduleExistsPred64 := fun n D μ₀ h₀ => by
  have c₀ := polyDef_8 h₀
  obtain ⟨g, g', y₀, hy, a, b, e₀, h_step_hyp_49124⟩ := ArtinGaloisStruct12 h₀
  have b' := mul_eq_one_comm.1 b
  obtain ⟨O, Ψ, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ := matrix_linear_prop_of_matrix_lem n D y₀ hy
  have p1 : ad D.L ℂ μ₀ * coreArithmeticDef_2384 (ad D.L ℂ μ₀) = -coreArithmeticDef_2384 (ad D.L ℂ μ₀) := by rw [coreArithmeticDef_2384, mul_smul_comm, mul_sub, ← mul_assoc, c₀, ← smul_neg, neg_sub]
  have p2 : coreArithmeticDef_2384 (ad D.L ℂ μ₀) * ad D.L ℂ μ₀ = -coreArithmeticDef_2384 (ad D.L ℂ μ₀) := by rw [coreArithmeticDef_2384, smul_mul_assoc, sub_mul, c₀, ← smul_neg, neg_sub]
  have core_arithmetic_ne_zero_lem_70 : ∀ v, ad D.L ℂ μ₀ *ᵥ v = -v → coreArithmeticDef_2384 (ad D.L ℂ μ₀) *ᵥ v = v := fun v e => by
    rw [coreArithmeticDef_2384, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
  obtain ⟨A, Y, e1, matrix_linear_eq_lem_9940⟩ := computable_abs_exists_lem (P := coreArithmeticDef_2384 (ad D.L ℂ μ₀)) (K := LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (d := matrixLinearDef_510 D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
    (fun v => by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, add_mul, p1, one_mul, neg_add_cancel, zero_mulVec])
    fun v q => core_arithmetic_ne_zero_lem_70 v (eq_neg_of_add_eq_zero_left (by simpa [add_mulVec] using q))
  have polynomial_rings_eq_lem_1446 : coreArithmeticDef_2384 (ad D.L ℂ μ₀) * A = A := by rw [← e1, Matrix.mul_assoc, matrix_linear_eq_lem_9940, Matrix.mul_one]
  have polynomial_rings_eq_lem_6492 : Y * coreArithmeticDef_2384 (ad D.L ℂ μ₀) = Y := by rw [← e1, ← Matrix.mul_assoc, matrix_linear_eq_lem_9940, Matrix.one_mul]
  have polynomial_rings_le_lem_1280 : ad D.L ℂ μ₀ * A = -A := by rw [← polynomial_rings_eq_lem_1446, ← Matrix.mul_assoc, p1, Matrix.neg_mul]
  have sumDef_106 : Y * ad D.L ℂ μ₀ = -Y := by rw [← polynomial_rings_eq_lem_6492, Matrix.mul_assoc, p2, Matrix.mul_neg]
  have submodule_eq_lem_196 : ∀ w, ad D.L ℂ μ₀ *ᵥ A *ᵥ w = -(A *ᵥ w) := fun w => by rw [mulVec_mulVec, polynomial_rings_le_lem_1280, neg_mulVec]
  have complexAnalyticDef_42 := fun w => (matrix_linear_eq_lem_6778 (matrix_linear_eq_zero_lem_1652 c₀ (submodule_eq_lem_196 w)).2).2
  have mp : ∀ w, g' *ᵥ A *ᵥ w ∈ O → g *ᵥ Ψ (g' *ᵥ A *ᵥ w) ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun w q => h_step_hyp_49124.le ⟨_, core_arithmetic_le_lem_1704.le ⟨_, q, rfl⟩, rfl⟩
  have tr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → SchemesCurvesNs116 D μ₀ (A *ᵥ w) (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) := fun w q => by
    have := (core_arithmetic_le_lem_2942 _ q).2.2.2.map a
    rwa [← e₀, mulVec_mulVec _ g g', b, one_mulVec] at this
  have matrix_linear_eventually_of_submodule_lem_4 := fun w q X => sum_eq_lem_20 (X := X) (d := matrixLinearDef_510 D μ₀) h₀ (connectedComponentIn_subset _ _ (mp w q)) (submodule_eq_lem_196 w) (tr w q)
  have sj : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∃ w, g' *ᵥ A *ᵥ w ∈ O ∧ g *ᵥ Ψ (g' *ᵥ A *ᵥ w) = μ := fun μ q => by
    obtain ⟨_, ⟨ξ, m, rfl⟩, rfl⟩ := ((congrArg _ core_arithmetic_le_lem_1704).trans h_step_hyp_49124).ge q
    refine ⟨Y *ᵥ g *ᵥ ξ, ?_⟩
    rw [mulVec_mulVec _ A Y, e1, core_arithmetic_ne_zero_lem_70 _ (by rw [e₀, ← a.matrix_linear_le_of_matrix_lem_2, (core_arithmetic_le_lem_2942 ξ m).1, mulVec_neg]), mulVec_mulVec, b', one_mulVec]
    exact ⟨m, rfl⟩
  have fr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → IsFrame D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) ((e2 D (-(A *ᵥ w)))ᵀ * Yᵀ :) := fun w q => by
    have k : Y * e2 D (-(A *ᵥ w)) * e2 D (A *ᵥ w) = Y := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (complexAnalyticDef_42 w), Matrix.mul_one]
    rw [← transpose_mul]
    refine ⟨mp w q, (submoduleDef_184 (X := Y * e2 D (-(A *ᵥ w)))).2 ((matrix_linear_eventually_of_submodule_lem_4 w q _).2 (by rw [k]; exact sumDef_106)),
      (rank_transpose (Y * e2 D (-(A *ᵥ w)))).trans ((rank_le_height _).antisymm ?_)⟩
    have := rank_mul_le_left (Y * e2 D (-(A *ᵥ w))) (e2 D (A *ᵥ w) * A)
    rwa [← Matrix.mul_assoc, k, matrix_linear_eq_lem_9940, rank_one, Fintype.card_fin] at this
  have cont_eq_zero_lem : ∀ w w' F, g' *ᵥ A *ᵥ w ∈ O → g' *ᵥ A *ᵥ w' ∈ O → IsFrame D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) F →
      IsFrame D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w')) F → w = w' := fun w w' F q q' f f' => by
    have r := (rank_transpose (of F)).trans f.2.2
    replace f := (submoduleDef_184 (X := (of F)ᵀ)).1 f.2.1
    replace f' := (submoduleDef_184 (X := (of F)ᵀ)).1 f'.2.1
    generalize (of F)ᵀ = X at f f' r
    have z : ad D.L ℂ (A *ᵥ w) * A = 0 := by
      have := congrArg (· * A) (matrix_linear_eq_zero_lem_1652 c₀ (submodule_eq_lem_196 w)).1
      simpa only [Matrix.mul_assoc, polynomial_rings_eq_lem_1446, Matrix.zero_mul] using this
    have k := abs_ne_zero_lem_140 ((matrix_linear_eventually_of_submodule_lem_4 w q X).1 f)
    rw [← e1, ← Matrix.mul_assoc, Matrix.mul_assoc X, show e2 D (A *ᵥ w) * A = A by
      simp [e2, Matrix.add_mul, pow_two, Matrix.mul_assoc, z]] at k
    refine mulVec_injective_of_isUnit (A := X * A) (mulVec_surjective_iff_isUnit.1 fun u => ?_) ?_
    · obtain ⟨x, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range X.mulVecLin) (r.trans (by simp))).ge (x := u) trivial
      exact ⟨Y *ᵥ e2 D (-(A *ᵥ w)) *ᵥ x, by
        rw [mulVec_mulVec, k, mulVec_mulVec, Matrix.mul_assoc, complexAnalyticDef_42, Matrix.mul_one, mulVecLin_apply]⟩
    · have := (matrix_le_lem_204 f (tr w q)).trans (matrix_le_lem_204 f' (tr w' q')).symm
      rwa [mulVec_add, mulVec_add, add_right_inj, mulVec_mulVec, mulVec_mulVec] at this
  have al : ∀ w, AnalyticAt ℝ (fun w => g' *ᵥ A *ᵥ w) w := fun w => (matrix_linear_eq_lem_6810 _).comp (matrix_linear_eq_lem_6810 w)
  refine ⟨Yᵀ, A, {w | g' *ᵥ A *ᵥ w ∈ O}, fun w => g *ᵥ Ψ (g' *ᵥ A *ᵥ w), isOpen_iff_mem_nhds.2 fun w q =>
    ((al w).continuousAt.tendsto.eventually (core_arithmetic_le_lem_2942 _ q).2.1).mono fun w k => k ?_,
    matrix_linear_le_lem_2040.linear_preimage ((g'.mulVecLin ∘ₗ A.mulVecLin).restrictScalars ℝ), ⟨mp, fun w q w' q' e => cont_eq_zero_lem w w' _ q q' (fr w q)
      ((congrArg (IsFrame D μ₀ · _) e).mp (fr w q)), sj⟩, fun w q => (matrix_linear_eq_lem_6810 _).comp ((core_arithmetic_le_lem_2942 _ q).2.2.1.comp (f := fun w => g' *ᵥ A *ᵥ w) (al w)),
    by simp only [mulVec_zero, core_arithmetic_le_lem_1400, ← e₀], polynomial_rings_le_lem_1280, by rw [← transpose_mul, matrix_linear_eq_lem_9940, transpose_one], fr, fun μ μ' F f f' => ?_⟩
  · rw [show m₀ D y₀ = g' *ᵥ μ₀ by rw [e₀, mulVec_mulVec, b', one_mulVec], ← (a.core_arithmetic_eq_lem_90 b).matrix_linear_le_of_matrix_lem_2, submodule_eq_lem_196, mulVec_neg]
  · obtain ⟨w, q, rfl⟩ := sj μ f.1
    obtain ⟨w', q', rfl⟩ := sj μ' f'.1
    rw [cont_eq_zero_lem w w' F q q' f f']

end MixedShimura.S.SchemesCurvesNs948
