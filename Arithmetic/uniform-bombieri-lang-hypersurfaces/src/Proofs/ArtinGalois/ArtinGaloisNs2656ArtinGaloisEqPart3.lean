import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs2372
import Proofs.ArtinGalois.MatrixLinearNs1860CoreArithmeticNs3620
import Proofs.ArtinGalois.ArtinGaloisNs2656ArtinGaloisEq
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs2656
open IntermediateField GT Set UniformBounds UniformBounds.MatrixLinearNs1860
open DynamicalSetting (ArtinGaloisStruct462)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [CharZero k]
section
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {m : ℕ}

theorem artin_galois_eq_lem_9162 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (j : K →ₐ[k] L) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) (fr : UniformBounds.WittSubspaceNs64 F j) (h : ConvexMeasureSitesNs k K m) : ConvexMeasureSitesNs F L m := by
  have := submoduleDef_248 k F
  obtain ⟨σ, _, _, z, D, polynomial_rings_iff_lem_218, g, matrixLinearDef_936, hg⟩ := h
  have h_step_hyp_63204 : IsTranscendenceBasis F (j ∘ z) :=
    (CoreArithmeticNs3646.polynomial_rings_prop_lem_1586 j polynomial_rings_iff_lem_218.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j polynomial_rings_iff_lem_218.tb fr.1)
  obtain ⟨D', h_step_hyp_38630, -⟩ := (matrixLinearDef_1116 F L (ArtinGaloisNs1562.matrix_linear_prop_lem_232 j fr.1 polynomial_rings_iff_lem_218.fg) σ _ h_step_hyp_63204).1
  have r : ∀ a ∈ CombinatoricsGraphNs470 D m, j a ∈ CombinatoricsGraphNs470 D' m := fun a ha => (core_arithmetic_eq_lem_20596 k F L K j polynomial_rings_eq_lem_2166 fr σ z D D' m polynomial_rings_iff_lem_218 h_step_hyp_38630).ge (Submodule.subset_span ⟨a, ha, rfl⟩)
  have a1 := r g (artin_galois_iff_lem_86.2 fun O o => (hg O o).mono ((inv_le_one₀ (val_le_lem_114 z O)).2 (artin_galois_le_lem_100 z O)))
  have a2 := fun i => r (z i * g) (artin_galois_iff_lem_86.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (val_le_lem_114 z O)).2 ((val_le_lem_190 z O i).trans_eq (one_mul _).symm)))
  have ideal_zmod_eventually_lem : j g ≠ 0 := (map_ne_zero j).2 matrixLinearDef_936
  refine (matrix_linear_eq_lem_10882 F L h_step_hyp_38630.fg σ _ D' h_step_hyp_38630 m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, a1, ideal_zmod_eventually_lem⟩,
    artin_galois_eq_lem_722 (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, a2 i, _, a1, ?_⟩)) h_step_hyp_63204.isAlgebraic_field⟩
  rw [map_mul, mul_div_cancel_right₀ _ ideal_zmod_eventually_lem]
  rfl

theorem artin_galois_eq_lem_9824 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (j : K →ₐ[k] L) (f : ArtinGaloisNs k K) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) (fr : UniformBounds.WittSubspaceNs64 F j) (h : ConvexMeasureSitesNs F L m) : ConvexMeasureSitesNs k K m := by
  classical
  have := submoduleDef_248 k F
  obtain ⟨σ, _, z, tb⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 f
  have := Fintype.ofFinite σ
  have h_step_hyp_63204 : IsTranscendenceBasis F (j ∘ z) :=
    (CoreArithmeticNs3646.polynomial_rings_prop_lem_1586 j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j tb fr.1)
  obtain ⟨D, polynomial_rings_iff_lem_218, -⟩ := (matrixLinearDef_1116 k K f σ z tb).1
  obtain ⟨D', h_step_hyp_38630, -⟩ := (matrixLinearDef_1116 F L (ArtinGaloisNs1562.matrix_linear_prop_lem_232 j fr.1 f) σ _ h_step_hyp_63204).1
  have e := core_arithmetic_eq_lem_20596 k F L K j polynomial_rings_eq_lem_2166 fr σ z D D' m polynomial_rings_iff_lem_218 h_step_hyp_38630
  obtain ⟨n0, al⟩ := (matrix_linear_eq_lem_10882 F L h_step_hyp_38630.fg σ _ D' h_step_hyp_38630 m).2.2.2.1.1 h
  have n1 : CombinatoricsGraphNs470 D m ≠ ⊥ := fun b => n0 (by rw [e, b]; simp)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 n1
  refine (matrix_linear_eq_lem_10882 k K f σ z D polynomial_rings_iff_lem_218 m).2.2.2.1.2 ⟨n1, artin_galois_prop_lem_2776 (F := F) j _ (artin_galois_eq_lem_722 (adjoin_le_iff.2 ?_) al)
    (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ)) fr.2⟩
  have q : ∀ y ∈ CombinatoricsGraphNs470 D' m, y / j u ∈ adjoin F (range (j.comp (adjoin k {a | ∃ g ∈ CombinatoricsGraphNs470 D m, ∃ g' ∈ CombinatoricsGraphNs470 D m, a = g / g'}).val)) := fun y hy =>
    mvpoly_poly_ne_zero_lem_320 _ (fun c => IntermediateField.algebraMap_mem _ c) (by
      rintro _ ⟨a, ha, rfl⟩
      exact subset_adjoin _ _ (mem_range.2 ⟨⟨a / u, subset_adjoin _ _ (mem_setOf.2 ⟨a, ha, u, hu, rfl⟩)⟩, map_div₀ j a u⟩)) (e.le hy)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 u0) a b]
  exact div_mem (q a ha) (q b hb)
end

theorem artin_galois_prop_lem_310 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (artin_galois_prop_of_mvpoly_poly_lem_186 : UniformBounds.IsPolynomialRingsNeZeroPred12) [Algebra ArtinGaloisStruct462 k] {n m w : ℕ} (f : ArtinGaloisNs k K) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K)
    (t : Algebra.trdeg k K = n) (m0 : 0 < m) (h : ConvexMeasureSitesNs k K m) (hw : (n + 2) * (m + 1) ^ 2 ≤ w) : CoreArithmeticNs3620 k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_step_hyp_51936⟩ := ArtinGaloisNs2750.convexMeasureDef_26 ArtinGaloisStruct462 f polynomial_rings_eq_lem_2166
  have := submoduleDef_248 ArtinGaloisStruct462 k₁
  exact (mvpoly_poly_eq_lem_4 matrixLinearDef_1116 sum_iff_lem_44 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 K₁.val f₂ h_step_hyp_51936 fr w).1 (ArtinGaloisStruct12 matrix_linear_eq_lem_10882 artin_galois_prop_of_mvpoly_poly_lem_186 f₁ m0 (fr.2.symm.trans t) (artin_galois_eq_lem_9824 matrixLinearDef_1116 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 K₁.val f₂ h_step_hyp_51936 fr h)
    ((Nat.le.intro (k := m * m + n * m + n + m + 1) (by ring)).trans hw))

theorem matrix_linear_exists_lem_284 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (artin_galois_prop_of_mvpoly_poly_lem_186 : UniformBounds.IsPolynomialRingsNeZeroPred12) : UniformPoints2.IsCardEqPred4 := by
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 m m0 lv w hw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra ArtinGaloisStruct462 F) := by
    have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := submoduleDef_248 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K fg F
  exact artin_galois_eq_lem_548 matrix_linear_eq_lem_10882 ((mvpoly_poly_eq_lem_4 matrixLinearDef_1116 sum_iff_lem_44 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 j fg polynomial_rings_eq_lem_2166 fr w).2 (artin_galois_prop_lem_310 matrixLinearDef_1116 sum_iff_lem_44 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 artin_galois_prop_of_mvpoly_poly_lem_186 (ArtinGaloisNs1562.matrix_linear_prop_lem_232 j fr.1 fg) (sum_iff_lem_44.1 k F L K j fg polynomial_rings_eq_lem_2166 fr).1
    (fr.2.trans (polynomial_rings_iff_lem_218.tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ))) m0 (artin_galois_eq_lem_9162 matrixLinearDef_1116 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 j polynomial_rings_eq_lem_2166 fr lv) hw)) polynomial_rings_iff_lem_218
end UniformPoints2.ArtinGaloisNs2656
