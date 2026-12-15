import Proofs.MatrixLinear.CoreArithmeticNs3312MatrixLinearMem
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_mem_lem_60 (R : Type) [Field R] (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R γ ∈ symplecticGroup (Fin g) R := by
  have h := congrArg (fun x : AbelianHeightsNs14 g ℤ => x.map (Int.castRingHom R)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, map_J] at h
  exact SymplecticGroup.mem_iff.2 h
theorem matrix_eq_lem_544 (R : Type) [Field R] (γ : IsMultiplicativeSpectrumPoint g) : (complexAnalyticDef_30 R γ)⁻¹ = complexAnalyticDef_30 R γ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← matrix_eq_lem_660, mul_inv_cancel, matrix_eq_lem_334])

theorem matrix_linear_eq_lem_9062 : IsPolynomialRingsEqPred556 := by
  intro m1 log_sum_prod_exists_lem _ dg g r Γ _ π b c B L A a ha ⟨s₀, t₀, matrix_linear_le_lem_662, h_ne_hyp_266⟩ x hx S hS
  classical
  let W := ℚ × ↥(submoduleDef_240 g ℚ) × MatrixLinearNs2262 g r ℚ × MatrixLinearNs1734 r ℚ
  let Y : W →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ := matrixLinearDef_1478 m1 ℚ ∘ₗ LinearMap.id.prodMap ((submoduleDef_240 g ℚ).subtype.prodMap LinearMap.id)
  have hY : ∀ w : W, Y w = linearRecurrenceDef w.1 w.2.1.1 w.2.2.1 w.2.2.2 := fun _ => rfl
  obtain ⟨n, ⟨β⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℚ W) := ⟨_, ⟨Module.finBasis ℚ W⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : Γ → AbelianHeightsNs14 (g + r) ℚ, ∀ γ, G γ = combinatorics_graph_eq_lem_20 (complexAnalyticDef_30 ℚ (π γ)) (b γ) (c γ) := ⟨_, fun _ => rfl⟩
  have hc : ∀ γ (w : W), G γ * Y w * (G γ)⁻¹ - Y w = linearRecurrenceDef 0 (complexAnalyticDef_136 ℚ (π γ) w.2.1.1 - w.2.1.1)
      (complexAnalyticDef_30 ℚ (π γ) * w.2.2.1 - w.2.2.1 + (w.1 • b γ - complexAnalyticDef_136 ℚ (π γ) w.2.1.1 * b γ))
      (matrixLinearDef_962 (b γ) (complexAnalyticDef_30 ℚ (π γ) * w.2.2.1) - (2 : ℚ)⁻¹ • matrixLinearDef_962 (b γ) (complexAnalyticDef_136 ℚ (π γ) w.2.1.1 * b γ) + (2 * w.1) • c γ) := by
    intro γ w
    obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := (log_sum_prod_exists_lem g r).1 ℚ
    have u := SymplecticGroup.symplectic_det ((linear_recurrence_eq_lem_486 _).2 ⟨_, matrix_mem_lem_60 ℚ (π γ), b γ, c γ, A.IsAbsPropPred42.IsMatrixSumEqPred2 γ, hG γ⟩).1
    rw [hY, hG, (linear_recurrence_eq_lem_500 _ (matrix_mem_lem_60 ℚ (π γ)) (b γ) (c γ)).2.2 _ _ _ _ w.2.1.2, ← hG, Matrix.mul_nonsing_inv_cancel_right _ _ u,
      polynomial_rings_mem_lem_640 m1, matrix_eq_lem_544, sub_self]
    congr 1 <;> rw [complexAnalyticDef_136] <;> abel
  have key : (fun k => linearRecurrenceDef 0 a x S * Y (β k) - Y (β k) * linearRecurrenceDef 0 a x S) ∈
      Submodule.span ℚ (Set.range fun γ k => G γ * Y (β k) * (G γ)⁻¹ - Y (β k)) := by
    refine matrix_linear_mem_of_submodule_lem_138 _ _ fun φ hφ => ?_
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin n → (ℚ × AbelianHeightsNs14 g ℚ × MatrixLinearNs2262 g r ℚ × MatrixLinearNs1734 r ℚ) →ₗ[ℚ] ℚ,
        ∀ F : Fin n → ℚ × AbelianHeightsNs14 g ℚ × MatrixLinearNs2262 g r ℚ × MatrixLinearNs1734 r ℚ, φ (fun k => matrixLinearDef_1478 m1 ℚ (F k)) = ∑ k, ψ k (F k) :=
      ⟨fun k => φ ∘ₗ LinearMap.single ℚ (fun _ => AbelianHeightsNs14 (g + r) ℚ) k ∘ₗ matrixLinearDef_1478 m1 ℚ, fun F => by
        rw [← Finset.univ_sum_single (fun k => matrixLinearDef_1478 m1 ℚ (F k)), map_sum]; rfl⟩
    obtain ⟨polynomial_rings_eq_lem_1186, polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14, hψ'⟩ : ∃ (polynomial_rings_eq_lem_1186 : Fin n → AbelianHeightsNs14 g ℚ →ₗ[ℚ] ℚ) (polynomial_rings_eq_lem_7434 : Fin n → MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ)
        (norm_abs_exists_lem_14 : Fin n → MatrixLinearNs1734 r ℚ →ₗ[ℚ] ℚ), ∀ (a' : Fin n → AbelianHeightsNs14 g ℚ) (v' : Fin n → MatrixLinearNs2262 g r ℚ) (S' : Fin n → MatrixLinearNs1734 r ℚ),
        φ (fun k => linearRecurrenceDef 0 (a' k) (v' k) (S' k)) = ∑ k, (polynomial_rings_eq_lem_1186 k (a' k) + polynomial_rings_eq_lem_7434 k (v' k) + norm_abs_exists_lem_14 k (S' k)) :=
      ⟨fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _, fun a' v' S' =>
        (hψ fun k => (0, a' k, v' k, S' k)).trans (Finset.sum_congr rfl fun k _ => by
          simp only [LinearMap.comp_apply, ← map_add, LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk_add_mk,
            add_zero, zero_add])⟩
    have combinatoricsGraphDef_90 : ∀ z : AbelianHeightsNs14 g ℚ, MatrixLinearNs730 π fun γ => complexAnalyticDef_136 ℚ (π γ) z := fun z =>
      (matrix_eq_lem_2604.mul (matrix_eq_lem_928 z)).mul fun i j => mvpoly_poly_sum_mem_lem_30 (matrix_eq_lem_1208 (matrix_eq_lem_2604 i j)) fun γ => by simp only [map_inv]
    have hd := dg g r Γ π b c B L A (fun _ => ∑ k, (2 * (β k).1) • norm_abs_exists_lem_14 k)
      (fun γ => ∑ k, (-(2 : ℚ)⁻¹) • ((matrixDef_206 ℚ).compr₂ (norm_abs_exists_lem_14 k)).compl₂
        (mulLeftLinearMap (Fin r) ℚ (complexAnalyticDef_136 ℚ (π γ) (β k).2.1.1)))
      (fun γ => ∑ k, ((β k).1 • polynomial_rings_eq_lem_7434 k - polynomial_rings_eq_lem_7434 k ∘ₗ mulLeftLinearMap (Fin r) ℚ (complexAnalyticDef_136 ℚ (π γ) (β k).2.1.1) +
        norm_abs_exists_lem_14 k ∘ₗ (matrixDef_206 ℚ).flip (complexAnalyticDef_30 ℚ (π γ) * (β k).2.2.1)))
      (fun γ => ∑ k, (polynomial_rings_eq_lem_1186 k (complexAnalyticDef_136 ℚ (π γ) (β k).2.1.1 - (β k).2.1.1) + polynomial_rings_eq_lem_7434 k (complexAnalyticDef_30 ℚ (π γ) * (β k).2.2.1 - (β k).2.2.1)))
      (fun _ => matrix_linear_mem_lem_332 _)
      (fun y z => mvpoly_poly_sum_mem_lem_30 (artin_galois_lt_of_sum_lem fun k => abs_eq_lem_568 (matrix_linear_mem_lem_332 (-(2 : ℚ)⁻¹))
        (((combinatoricsGraphDef_90 (β k).2.1.1).mul (matrix_eq_lem_928 z)).matrix_linear_prop_of_mvpoly_poly_lem_16 (norm_abs_exists_lem_14 k ∘ₗ matrixDef_206 ℚ y))) fun γ => by
          rw [LinearMap.sum_apply, LinearMap.sum_apply]; rfl)
      (fun y => mvpoly_poly_sum_mem_lem_30 (artin_galois_lt_of_sum_lem fun k => matrix_linear_mem_lem_892 (matrix_linear_mem_lem_2342 (matrix_linear_mem_lem_332 ((β k).1 * polynomial_rings_eq_lem_7434 k y))
        (((combinatoricsGraphDef_90 (β k).2.1.1).mul (matrix_eq_lem_928 y)).matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_eq_lem_7434 k)))
        ((matrix_eq_lem_2604.mul (matrix_eq_lem_928 (β k).2.2.1)).matrix_linear_prop_of_mvpoly_poly_lem_16 (norm_abs_exists_lem_14 k ∘ₗ matrixDef_206 ℚ y))) fun γ => by rw [LinearMap.sum_apply]; rfl)
      (artin_galois_lt_of_sum_lem fun k => matrix_linear_mem_lem_892 (MatrixLinearNs730.matrix_linear_prop_of_mvpoly_poly_lem_16 (fun i j => matrix_linear_mem_lem_2342 (combinatoricsGraphDef_90 (β k).2.1.1 i j) (matrix_linear_mem_lem_332 _)) (polynomial_rings_eq_lem_1186 k))
        (MatrixLinearNs730.matrix_linear_prop_of_mvpoly_poly_lem_16 (fun i j => matrix_linear_mem_lem_2342 ((matrix_eq_lem_2604.mul (matrix_eq_lem_928 (β k).2.2.1)) i j) (matrix_linear_mem_lem_332 _)) (polynomial_rings_eq_lem_7434 k)))
      (fun γ => by
        have h1 := hφ _ (Submodule.subset_span ⟨γ, rfl⟩)
        simp only [hc] at h1
        rw [hψ'] at h1
        rw [← h1]
        simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply, matrix_linear_eq_lem_12076,
          mulLeftLinearMap_apply, smul_eq_mul]
        ring)
    have e1 := (hd 1).1 S hS
    have e2 := ((hd 1).2.1 x hx).2
    have matrix_linear_eq_lem_9940 : ∑ k, (polynomial_rings_eq_lem_1186 k (a * (β k).2.1.1 - (β k).2.1.1 * a) + polynomial_rings_eq_lem_7434 k (a * (β k).2.2.1)) = 0 := by
      have h1 : ∀ v : MatrixLinearNs2262 g r ℚ, a * v = ∑ γ ∈ s₀, t₀ γ • (complexAnalyticDef_30 ℚ (π γ) * v - v) := fun v => by
        conv_lhs => rw [matrix_linear_le_lem_662]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      simp only [h_ne_hyp_266, h1, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun γ _ => by rw [← Finset.smul_sum, (hd γ).2.2, smul_zero]
    have matrix_linear_eq_lem_662 := fun k => matrix_linear_eq_lem_6970 m1 (c := 0) (v := x) (S := S) (c' := (β k).1) (a' := (β k).2.1.1) (v' := (β k).2.2.1)
      (S' := (β k).2.2.2) ha (β k).2.1.2
    simp only [hY, matrix_linear_eq_lem_662]
    rw [hψ', ← add_zero (0 : ℚ), ← add_zero (0 + 0 : ℚ)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg₂ _ e1 e2) matrix_linear_eq_lem_9940)
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, matrix_linear_eq_lem_12076, mulLeftLinearMap_apply, smul_eq_mul, map_one, complexAnalyticDef_136,
      inv_one, matrix_eq_lem_334, Matrix.one_mul, Matrix.mul_one]
    ring
  obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 key
  refine ⟨t.support, t, fun Z ⟨IsConvexMeasureExistsPred82, c₀, hc₀⟩ => ?_⟩
  obtain ⟨a', v', S', h1, -, rfl⟩ := ((m1 g r).2.1 ℚ Z (-c₀)).1 ⟨IsConvexMeasureExistsPred82, by simpa only [neg_neg] using hc₀⟩
  have hD : (LinearMap.mulLeft ℚ (linearRecurrenceDef 0 a x S) - LinearMap.mulRight ℚ (linearRecurrenceDef 0 a x S)) ∘ₗ Y =
      ∑ γ ∈ t.support, t γ • (LinearMap.mulRight ℚ (G γ)⁻¹ ∘ₗ LinearMap.mulLeft ℚ (G γ) - LinearMap.id) ∘ₗ Y :=
    β.ext fun k => by
      have h2 := congrFun ht k
      rw [Finsupp.sum, Finset.sum_apply] at h2
      rw [LinearMap.sum_apply]
      exact h2.symm
  have h3 := LinearMap.congr_fun hD (-c₀, ⟨a', h1⟩, v', S')
  rw [LinearMap.sum_apply] at h3
  simp only [← hG]
  exact h3

open scoped MatrixOrder ComplexOrder in
theorem matrix_linear_eq_lem_3776 : IsComplexAnalyticEqPred246 := by
  intro l1 core_arithmetic_le_lem_6338 g r 𝔫 τ N x hn hN
  obtain ⟨hcc, -, hQ, diff_det_eq_of_matrix_lem_6, -⟩ := (l1 g).1 τ hn.1
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have ht : ∀ z : AbelianHeightsNs14 g ℝ, (matrixMatrixDef_14 z)ᴴ = matrixMatrixDef_14 zᵀ := fun z => by ext i j; simp [matrixMatrixDef_14]
  have hQ' : matrixMatrixDef_14 (matrixMatrixDef_250 τ) = (matrixMatrixDef_14 P)ᴴ * matrixMatrixDef_14 P := by rw [ht, ← matrix_eq_lem_692, hP]; rfl
  have h_step_hyp_50860 : ∀ z : MatrixLinearNs2262 g r ℂ, (zᴴ * (matrixMatrixDef_14 (matrixMatrixDef_250 τ) * z)).trace = 0 → z = 0 := fun z hz => by
    rw [hQ', Matrix.mul_assoc, ← Matrix.mul_assoc zᴴ, ← conjTranspose_mul, trace_conjTranspose_mul_self_eq_zero_iff] at hz
    have h1 : matrixMatrixDef_14 (matrixMatrixDef_250 τ)⁻¹ * matrixMatrixDef_14 (matrixMatrixDef_250 τ) = 1 := by
      rw [← matrix_eq_lem_692, Matrix.nonsing_inv_mul _ (by rw [diff_det_eq_of_matrix_lem_6]; exact isUnit_one)]
      exact Matrix.map_one _ ofReal_zero ofReal_one
    rw [← Matrix.one_mul z, ← h1, hQ', Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]
  have hadj : ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, ∃ a' ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, aᴴ * matrixMatrixDef_14 (matrixMatrixDef_250 τ) = matrixMatrixDef_14 (matrixMatrixDef_250 τ) * a' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A, hA, rfl⟩ := hz
      refine ⟨_, submodule_mem_lem_86 ((core_arithmetic_le_lem_6338 g 𝔫 τ hn).1 _ (matrix_linear_iff_of_submodule_matrix_lem_4 (U := 𝔫.toSubmodule) hA)), ?_⟩
      have mvpoly_poly_submodule_exists_lem_6 := eq_neg_of_add_eq_zero_left (mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℝ).toAddMonoidHom (hn.2.1 A hA))
      change (A.map (Rat.cast : ℚ → ℝ))ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * A.map (Rat.cast : ℚ → ℝ)) at mvpoly_poly_submodule_exists_lem_6
      rw [OptimalSubvarieties.toC, ← matrix_linear_exists_of_matrix_lem_26, ht, ← matrix_eq_lem_692, ← matrix_eq_lem_692, matrixMatrixDef_250, Matrix.mul_neg, ← Matrix.mul_assoc, mvpoly_poly_submodule_exists_lem_6, Matrix.neg_mul,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc (artinGaloisDef_132 τ), Matrix.mul_assoc _ (artinGaloisDef_132 τ), ← Matrix.mul_assoc (artinGaloisDef_132 τ) (artinGaloisDef_132 τ),
        hcc, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', h1, h2⟩ := hy
      obtain ⟨z', h3, h4⟩ := hz
      exact ⟨_, add_mem h1 h3, by rw [conjTranspose_add, Matrix.add_mul, h2, h4, Matrix.mul_add]⟩
    | smul t y _ hy =>
      obtain ⟨y', h1, h2⟩ := hy
      exact ⟨star t • y', Submodule.smul_mem _ _ h1, by rw [conjTranspose_smul, Matrix.smul_mul, h2, Matrix.mul_smul]⟩
  let β : LinearMap.BilinForm ℝ (MatrixLinearNs2262 g r ℂ) := LinearMap.mk₂ ℝ (fun u w => (wᴴ * (matrixMatrixDef_14 (matrixMatrixDef_250 τ) * u)).trace.re)
    (fun _ _ _ => by simp only [Matrix.mul_add, trace_add, add_re])
    (fun _ _ _ => by simp only [Matrix.mul_smul, trace_smul, smul_re])
    (fun _ _ _ => by simp only [conjTranspose_add, Matrix.add_mul, trace_add, add_re])
    (fun _ _ _ => by simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_re])
  have hβ : ∀ u w, β u w = (wᴴ * (matrixMatrixDef_14 (matrixMatrixDef_250 τ) * u)).trace.re := fun _ _ => rfl
  have hrefl : β.IsRefl := fun u w h => by
    rw [hβ] at h ⊢
    rw [← h, ← conj_re, ← star_def, ← trace_conjTranspose, hQ']
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h_step_hyp_7524 : ∀ y ∈ β.orthogonal (N.restrictScalars ℝ), ∀ z ∈ N, (yᴴ * (matrixMatrixDef_14 (matrixMatrixDef_250 τ) * z)).trace = 0 := by
    intro y hy z hz
    have h1 : β z y = 0 := hy z hz
    have h2 : β (I • z) y = 0 := hy _ (N.smul_mem I hz)
    rw [hβ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at h2
    exact Complex.ext h1 h2
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := N.restrictScalars ℝ) hrefl).2
    (Submodule.disjoint_def.2 fun z h1 h2 => h_step_hyp_50860 z (h_step_hyp_7524 z h2 z h1))
  obtain ⟨n, hn', y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  refine ⟨y, by rwa [add_sub_cancel_right], fun a ha => h_step_hyp_50860 _ ?_⟩
  obtain ⟨a', h1, h2⟩ := hadj a ha
  have h3 : a * y ∈ N := by
    have := N.sub_mem (hN a ha).1 ((hN a ha).2 n hn')
    rwa [Matrix.mul_add, add_sub_cancel_left] at this
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, h2, Matrix.mul_assoc]
  exact h_step_hyp_7524 y hy _ ((hN a' h1).2 _ h3)

theorem matrix_linear_eq_zero_lem_120 (core_arithmetic_le_lem_6338 : MatrixLinearNs992) {𝔫 : Lie g} {τ : ArtinGaloisNs1088 g} (hn : MatrixLinearNs2372.ArtinGaloisNs1668 𝔫 τ) :
    (∀ Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, (∀ Z ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, (Z * Y).trace = 0) → Y = 0) ∧ ∃ p : AbelianHeightsNs14 g ℂ →ₗ[ℂ] AbelianHeightsNs14 g ℂ,
      ∀ Y, p Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫 ∧ ∀ Z ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, (Z * (Y - p Y)).trace = 0 := by
  have h1 : ∀ Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, (∀ Z ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, (Z * Y).trace = 0) → Y = 0 := fun Y hY h =>
    (Submodule.mem_bot ℂ).1 (matrix_linear_mem_of_submodule_matrix_lem_36 ⊥ Y fun l => by
      have h2 := (core_arithmetic_le_lem_6338 g 𝔫 τ hn).2.1 _ (matrix_linear_iff_of_submodule_matrix_lem_4 (U := 𝔫.toSubmodule) (artin_galois_iff_lem_156 hY l)) fun Z IsConvexMeasureExistsPred82 =>
        matrix_linear_le_of_submodule_matrix_lem (U := 𝔫.toSubmodule) (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ
          LinearMap.mulLeft ℝ ((Y.map l).map Rat.cast))) (fun A hA => by
            change ((Y.map l).map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ)).trace = 0
            have h3 : (Y.map l * A).trace = 0 := by
              rw [trace_mul_comm, ← matrix_linear_eq_of_matrix_lem_1268, ← AddMonoidHom.map_trace l]
              exact (congrArg l (h _ (submodule_mem_lem_172 hA))).trans (map_zero l)
            rw [← core_arithmetic_eq_of_matrix_lem]
            exact (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm.trans (by rw [h3, map_zero])) IsConvexMeasureExistsPred82
      rw [← matrix_linear_exists_of_matrix_lem_26, h2]
      exact (Submodule.mem_bot ℂ).2 (Matrix.map_zero _ ofReal_zero))
  let β : LinearMap.BilinForm ℂ (AbelianHeightsNs14 g ℂ) := (LinearMap.mul ℂ (AbelianHeightsNs14 g ℂ)).compr₂ (Matrix.traceLinearMap _ ℂ ℂ)
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := β) (W := OptimalSubvarieties.core_arithmetic_le_lem 𝔫)
    fun u w h => (trace_mul_comm w u).trans h).2 (Submodule.disjoint_def.2 fun z h2 h3 => h1 z h2 h3)
  refine ⟨h1, (OptimalSubvarieties.core_arithmetic_le_lem 𝔫).projection _ hc, fun Y => ⟨Submodule.projection_apply_mem hc Y, ?_⟩⟩
  refine (Submodule.projection_apply_eq_zero_iff hc).1 ?_
  rw [map_sub, Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc Y), sub_self]

theorem matrix_linear_exists_lem_1260 {𝔫 : Lie g} {a : AbelianHeightsNs14 g ℂ}
    (h : ∀ z : AbelianHeightsNs14 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * OptimalSubvarieties.toC z = OptimalSubvarieties.toC z * a) (z : AbelianHeightsNs14 g ℂ)
    (hz : ∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, z * b = b * z) : a * z = z * a :=
  matrix_linear_iff_lem_1120.1 (matrix_linear_mem_of_submodule_matrix_lem_36 (cen a) z fun l => matrix_linear_iff_lem_1120.2 (h _ fun b hb => by
    rw [← matrix_linear_eq_of_matrix_lem_1412, ← matrix_linear_eq_of_matrix_lem_1268]
    exact congrArg (fun x : AbelianHeightsNs14 g ℂ => x.map l) (hz _ (submodule_mem_lem_172 hb))))

theorem matrix_linear_eq_lem_12974 : IsComplexAnalyticEqPred158 := by
  intro _ core_arithmetic_le_lem_6338 g 𝔫 τ a hn ha h1 h2
  obtain ⟨nd, p, hp⟩ := matrix_linear_eq_zero_lem_120 core_arithmetic_le_lem_6338 hn
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := hp a
  generalize p a = n at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have s1 : PolynomialRingsNs660 (a - n) := (submoduleDef_240 g ℂ).sub_mem ha (matrix_linear_mem_lem_1566 hn.2.1 linear_recurrence_eq_lem_486)
  have c1 : ∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, (a - n) * b = b * (a - n) := fun b hb => by
    refine sub_eq_zero.1 (nd _ ?_ fun Z IsConvexMeasureExistsPred82 => ?_)
    · convert (OptimalSubvarieties.core_arithmetic_le_lem 𝔫).sub_mem (h2 b hb) (linear_recurrence_eq_zero_lem_28 linear_recurrence_eq_lem_486 hb) using 1
      noncomm_ring
    · rw [← linear_recurrence_eq_lem_500 _ (linear_recurrence_eq_zero_lem_28 hb IsConvexMeasureExistsPred82)]
      generalize a - n = ζ
      simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm b, Matrix.mul_assoc]
  have c2 : ∀ z : AbelianHeightsNs14 g ℂ, (∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, z * b = b * z) → (a - n) * z = z * (a - n) := fun z hz => by
    rw [Matrix.sub_mul, Matrix.mul_sub, matrix_linear_exists_lem_1260 h1 z hz, hz n linear_recurrence_eq_lem_486]
  refine ⟨a - n, by rwa [sub_sub_cancel], s1, ?_, c1, c2, fun y hy => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := (core_arithmetic_le_lem_6338 g 𝔫 τ hn).2.2.2.2.1
    have h3 := c2 (matrixMatrixDef_14 (artinGaloisDef_132 τ - A)) fun b hb => matrix_linear_iff_lem_1120.1 (submodule_le_lem_38 (cen _) (fun B hB => matrix_linear_iff_lem_1120.2 (by
      rw [OptimalSubvarieties.toC, ← matrix_linear_exists_of_matrix_lem_26, ← matrix_eq_lem_692, ← matrix_eq_lem_692, (hA' _ (matrix_linear_iff_of_submodule_matrix_lem_4 (U := 𝔫.toSubmodule) hB)).1])) hb)
    rw [matrix_eq_lem_682, Matrix.mul_sub (a - n), Matrix.sub_mul _ _ (a - n), c1 _ (submodule_mem_lem_86 hA)] at h3
    exact sub_left_injective h3
  · have e : ∀ b : AbelianHeightsNs14 g ℂ, PolynomialRingsNs660 b → b * (vecMulVec y y * J (Fin g) ℂ) - vecMulVec y y * J (Fin g) ℂ * b =
        (vecMulVec (b *ᵥ y) y + vecMulVec y (b *ᵥ y)) * J (Fin g) ℂ := fun b hb => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hb, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul y y bᵀ, vecMul_transpose, Matrix.add_mul]
    have h3 := c2 (vecMulVec y y * J (Fin g) ℂ) fun b hb => (sub_eq_zero.1 (by
      rw [e b (matrix_linear_mem_lem_1566 hn.2.1 hb), hy b hb]; simp)).symm
    rw [← sub_eq_zero, e _ s1] at h3
    have h4 := congrArg (fun X : AbelianHeightsNs14 g ℂ => X * J (Fin g) ℂ) h3
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at h4
    by_cases h0 : y = 0
    · rw [h0, mulVec_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    generalize (a - n) *ᵥ y = u at h4
    have h5 : ∀ i, u i * y j + y i * u j = 0 := fun i => congrFun (congrFun h4 i) j
    have core_arithmetic_eq_lem_23628 : u j = 0 := (mul_eq_zero.1 (show u j * y j = 0 by linear_combination h5 j / 2)).resolve_right hj
    ext i
    exact (mul_eq_zero.1 (show u i * y j = 0 by linear_combination h5 i - y i * core_arithmetic_eq_lem_23628)).resolve_right hj

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
