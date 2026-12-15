import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.EffectiveFormDerivExistsPred14
import Proofs.PolynomialRings.PolynomialRingsNs1772PolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs1772
open MvPolynomial IntermediateField Set
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 ComplexAnalyticNs2)

theorem polynomial_rings_eq_lem_1414 (abelianHeightsDef_160 : UniformPoints2.IsMvpolyPolyTotDegEventuallyPred) (ideal_prime_eq_lem_30 : UniformPoints2.IsMvpolyPolyIdealIffPred24) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.IsPolynomialRingsEqPred1386 := by
  intro k K _ _ cl _ _ φ ι _ y s r η n m f top tb pb
  obtain ⟨a, η', q, χ, A, B, i, v, ha, hq, hη, h_cont_hyp_212, coreArithmeticDef_2748, artinGaloisDef_92, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, z, q0, witt_subspace_eq_lem_336, matrix_linear_exists_lem_1364, sumDef_142, IsMvpolyPolyCoeffNeZeroPred, e⟩ := pb
  obtain ⟨c1, c2⟩ := abelianHeightsDef_160 k K φ ι y
  choose a₀ matrix_linear_eq_lem_13958 using fun l => c1 n _ (ha l)
  choose q₀ eq using fun o => c1 n _ (hq o).1
  obtain rfl : a = φ ∘ algebraMap k K ∘ a₀ := funext fun l => (matrix_linear_eq_lem_13958 l).symm
  obtain rfl : q = φ.comp (algebraMap k K) ∘ q₀ := funext fun o => (eq o).symm
  have polynomial_rings_eq_lem_2330 : ∀ {τ : Type} (w : τ → K), Sum.elim (φ ∘ algebraMap k K ∘ a₀) (φ ∘ w) = φ ∘ Sum.elim (algebraMap k K ∘ a₀) w := fun w => funext fun o => by
    cases o <;> rfl
  have matrix_linear_le_lem_2338 : ∀ {τ : Type} (w : τ → K) o, Sum.elim (algebraMap k K ∘ a₀) w o ∈ adjoin k (range w) := fun w =>
    Sum.rec (fun l => (adjoin k (range w)).algebraMap_mem (a₀ l)) fun j => subset_adjoin k _ (mem_range_self j)
  rw [polynomial_rings_eq_lem_2330] at hq
  choose h_eq_hyp_66 eη using fun o => SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582.polynomial_rings_exists_lem_386 φ (hq o).2
  obtain rfl : η' = φ ∘ h_eq_hyp_66 := funext fun o => (eη o).symm
  obtain ⟨χ, -, rfl⟩ := (c2 _).1 n χ h_cont_hyp_212
  obtain ⟨A, -, rfl⟩ := (c2 _).1 n A coreArithmeticDef_2748
  obtain ⟨B, -, rfl⟩ := (c2 _).1 n B artinGaloisDef_92
  rw [polynomial_rings_eq_lem_2330] at hη
  have top' : adjoin k (range h_eq_hyp_66) = ⊤ := top_le_iff.1 (top ▸ adjoin_le_iff.2 (range_subset_iff.2 fun o => polynomial_rings_mem_lem_276 ((SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582.mvpoly_poly_ne_zero_lem_320 φ).1 (hη o)) _ (matrix_linear_le_lem_2338 h_eq_hyp_66)))
  have core_arithmetic_ne_zero_lem_186 : ∀ j, ∃ w, ComplexAnalyticNs2 n (Sum.elim (algebraMap k K ∘ a₀) (h_eq_hyp_66 ∘ some)) (η (.inr j)) w ∧ ∀ c, v c j = φ (w (.inr c)) := fun j => by
    obtain ⟨v', h⟩ := IsMvpolyPolyCoeffNeZeroPred j
    replace h : ComplexAnalyticNs2 n (φ ∘ Sum.elim (algebraMap k K ∘ a₀) (h_eq_hyp_66 ∘ some)) (φ (η (.inr j))) (Sum.elim v' (v · j)) := polynomial_rings_eq_lem_2330 (h_eq_hyp_66 ∘ some) ▸ h
    choose w hw using SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582.polynomial_rings_exists_lem_550 φ h
    rw [← funext hw] at h
    exact ⟨w, (SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582.matrix_linear_exists_of_poly_lem φ).1 h, fun c => (hw (.inr c)).symm⟩
  choose w core_arithmetic_iff_lem_702 hw using core_arithmetic_ne_zero_lem_186
  have h_step_hyp_63204 : IsTranscendenceBasis k (h_eq_hyp_66 ∘ some) := matrix_linear_prop_lem_1326 tb fun j => polynomial_rings_eq_lem_6962 (core_arithmetic_iff_lem_702 j) _ (matrix_linear_le_lem_2338 _)
  obtain ⟨D, polynomial_rings_iff_lem_218, -⟩ := (matrixLinearDef_1116 k K (show (⊤ : IntermediateField k K).FG from top ▸ fg_adjoin_of_finite (finite_range η)) (Fin r) _ h_step_hyp_63204).1
  have coreArithmeticDef_1900 : (Matrix.of v).det = φ (IsDerivExistsPred14 D (η ∘ .inr)) := by
    rw [IsDerivExistsPred14, RingHom.map_det]
    congr 1
    ext c j
    refine (hw j c).trans (congrArg φ (polynomial_rings_eq_lem_3048 (core_arithmetic_iff_lem_702 j) (D c) (.inr c) (Sum.rec (fun l => ?_) fun b => ?_)))
    · exact ((D c).map_algebraMap (a₀ l)).trans (if_neg Sum.inr_ne_inl).symm
    · exact (polynomial_rings_iff_lem_218.dual c b).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)
  rw [pderiv_map, polynomial_rings_eq_of_mvpoly_poly_lem_240] at witt_subspace_eq_lem_336
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_240] at q0 matrix_linear_exists_lem_1364
  rw [witt_subspace_eq_lem_746] at z
  rw [witt_subspace_eq_lem_746, witt_subspace_eq_lem_746, coreArithmeticDef_1900, Function.comp_apply, ← map_pow, ← map_mul, ← map_mul, ← map_mul] at e
  let _ : Algebra k ℂ := (φ.comp (algebraMap k K)).toAlgebra
  exact ⟨h_eq_hyp_66, q₀, χ, A, B, i, D, top', polynomial_rings_iff_lem_218, ((ideal_prime_eq_lem_30 k ℂ _).1 cl χ).1 complex_analytic_eq_zero_of_mvpoly_poly_lem_12, (map_eq_zero φ).1 z, (map_eq_zero _).1 q0, (map_ne_zero _).1 witt_subspace_eq_lem_336, (map_ne_zero _).1 matrix_linear_exists_lem_1364,
    (map_eq_zero (φ.comp (algebraMap k K))).1 sumDef_142, φ.injective e⟩
end UniformPoints2.PolynomialRingsNs1772
