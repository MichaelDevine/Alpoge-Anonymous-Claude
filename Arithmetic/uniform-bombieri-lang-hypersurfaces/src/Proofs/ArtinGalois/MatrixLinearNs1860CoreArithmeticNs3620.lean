import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.ArtinGalois.ArtinGaloisNs1562TensorPower
import Proofs.MatrixLinear.ArtinGaloisNs1562MatrixLinearMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs2750ConvexMeasure26
import Proofs.MatrixLinear.MatrixLinearNs1860MatrixEq1402

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs1860
open IntermediateField GT Set
open DynamicalSetting (ArtinGaloisStruct462)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]

variable (k K) in
def CoreArithmeticNs3620 (w : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), ArtinGaloisNs1316 (k := k) z D ∧ IsSubmoduleAbsExistsPred18 k (CombinatoricsGraphNs470 D w : Set K)

theorem artin_galois_iff_lem_86 {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ CombinatoricsGraphNs470 D m ↔ ArtinGaloisNs636 D m (fun _ => 1) g := by simp only [CombinatoricsGraphNs470, submodule_iff_lem_30]

variable [CharZero k]

theorem artin_galois_eq_lem_548 (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) {w : ℕ} (h : CoreArithmeticNs3620 k K w) {z : σ → K} {D : σ → Derivation k K K} (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) : IsSubmoduleAbsExistsPred18 k (CombinatoricsGraphNs470 D w : Set K) := by
  obtain ⟨σ', _, _, z', D', h_step_hyp_38630, a⟩ := h
  obtain ⟨c, c0, hc⟩ := (matrix_linear_eq_lem_10882 k K polynomial_rings_iff_lem_218.fg σ' z' D' h_step_hyp_38630 w).2.2.1 σ z D polynomial_rings_iff_lem_218
  exact matrix_eq_lem_1402 (pow_ne_zero w c0) (fun g p => (hc w g).1 p) a

theorem ArtinGaloisStruct12 (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (artin_galois_prop_of_mvpoly_poly_lem_186 : UniformBounds.IsPolynomialRingsNeZeroPred12) [Algebra ArtinGaloisStruct462 k] (f : ArtinGaloisNs ArtinGaloisStruct462 k) {n m w : ℕ} (m0 : 0 < m) (t : Algebra.trdeg k K = n)
    (h : ConvexMeasureSitesNs k K m) (hw : (n + 1) * m + 1 + m + m * ((n + 1) * m + 1) ≤ w) : CoreArithmeticNs3620 k K w := by
  obtain ⟨σ, _, _, z, D, polynomial_rings_iff_lem_218, g, matrixLinearDef_936, hg⟩ := h
  have c : Fintype.card σ = n := by
    have e := polynomial_rings_iff_lem_218.tb.cardinalMk_eq_trdeg.trans t
    rw [Cardinal.mk_fintype] at e
    exact_mod_cast e
  have sp := artin_galois_prop_of_mvpoly_poly_lem_186 k K polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 f m g matrixLinearDef_936 hg
  rw [c] at sp
  exact ⟨σ, _, _, z, D, polynomial_rings_iff_lem_218, abs_le_lem_2164 (CombinatoricsGraphNs470 D) (artin_galois_iff_lem_86.2 fun O _ => core_arithmetic_eq_zero_lem_680.2 (map_one _).le)
    (fun a => (matrix_linear_eq_lem_10882 k K polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 a).2.1) z m0 matrixLinearDef_936
    (artin_galois_iff_lem_86.2 fun O o => (hg O o).mono ((inv_le_one₀ (val_le_lem_114 z O)).2 (artin_galois_le_lem_100 z O)))
    (fun i => artin_galois_iff_lem_86.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (val_le_lem_114 z O)).2 ((val_le_lem_190 z O i).trans_eq (one_mul _).symm))) sp hw⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem mvpoly_poly_eq_lem_4 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (j : K →ₐ[k] L) (f : ArtinGaloisNs k K) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K)
    (fr : WittSubspaceNs64 F j) (w : ℕ) : CoreArithmeticNs3620 k K w ↔ CoreArithmeticNs3620 F L w := by
  classical
  have := submoduleDef_248 k F
  obtain ⟨σ, _, z, tb⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 f
  have := Fintype.ofFinite σ
  have h_step_hyp_63204 : IsTranscendenceBasis F (j ∘ z) :=
    (CoreArithmeticNs3646.polynomial_rings_prop_lem_1586 j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j tb fr.1)
  obtain ⟨D, polynomial_rings_iff_lem_218, -⟩ := (matrixLinearDef_1116 k K f σ z tb).1
  obtain ⟨D', h_step_hyp_38630, -⟩ := (matrixLinearDef_1116 F L (ArtinGaloisNs1562.matrix_linear_prop_lem_232 j fr.1 f) σ _ h_step_hyp_63204).1
  have e := core_arithmetic_eq_lem_20596 k F L K j polynomial_rings_eq_lem_2166 fr σ z D D' w polynomial_rings_iff_lem_218 h_step_hyp_38630
  refine ⟨fun h => ⟨σ, inferInstance, inferInstance, _, D', h_step_hyp_38630, ?_⟩,
    fun h => ⟨σ, inferInstance, inferInstance, z, D, polynomial_rings_iff_lem_218, ideal_prime_eq_zero_lem j (sum_iff_lem_44.1 k F L K j f polynomial_rings_eq_lem_2166 fr).2.1 ?_⟩⟩
  · rw [e]
    exact up j fr.1 (artin_galois_eq_lem_548 matrix_linear_eq_lem_10882 h polynomial_rings_iff_lem_218)
  · rw [← e]
    exact artin_galois_eq_lem_548 matrix_linear_eq_lem_10882 h h_step_hyp_38630

theorem mid (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem_2 : UniformBounds.MatrixLinearNs2428) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) [Algebra ArtinGaloisStruct462 k] {n w : ℕ}
    (h : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k K →
      Algebra.trdeg k K = n → GeneralType k K → CoreArithmeticNs3620 k K w) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) (t : Algebra.trdeg k K = n)
    (gt : GeneralType k K) : CoreArithmeticNs3620 k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_step_hyp_51936⟩ := ArtinGaloisNs2750.convexMeasureDef_26 ArtinGaloisStruct462 gt.1 polynomial_rings_eq_lem_2166
  have := submoduleDef_248 ArtinGaloisStruct462 k₁
  exact (mvpoly_poly_eq_lem_4 matrixLinearDef_1116 sum_iff_lem_44 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 K₁.val f₂ h_step_hyp_51936 fr w).1 (h k₁ K₁ f₁ h_step_hyp_51936 (fr.2.symm.trans t) (deriv_norm_integral_le_lem_2 k₁ k K K₁ K₁.val f₂ fr gt))

theorem artin_galois_eq_lem_782 : UniformBounds.IsPolynomialRingsEqPred1108 := by
  intro matrixLinearDef_1116 sub deriv_norm_integral_le_lem_2 sum_iff_lem_44 _ core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 _ artin_galois_prop_of_mvpoly_poly_lem_186 hm0 n
  obtain ⟨m, m0, hm⟩ := hm0 n
  refine ⟨(n + 1) * m + 1 + m + m * ((n + 1) * m + 1), fun w hw k K _ _ _ _ z D polynomial_rings_eq_lem_2166 gt tb du => ?_⟩
  have polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra ArtinGaloisStruct462 F) := by
    have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := submoduleDef_248 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K gt.1 F
  have g := artin_galois_eq_lem_548 matrix_linear_eq_lem_10882 ((mvpoly_poly_eq_lem_4 matrixLinearDef_1116 sum_iff_lem_44 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 j gt.1 polynomial_rings_eq_lem_2166 fr w).2 (mid matrixLinearDef_1116 deriv_norm_integral_le_lem_2 sum_iff_lem_44 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 (n := n)
    (fun k K _ _ _ _ _ f polynomial_rings_eq_lem_2166 t gt => ArtinGaloisStruct12 matrix_linear_eq_lem_10882 artin_galois_prop_of_mvpoly_poly_lem_186 f m0 t (hm k K f polynomial_rings_eq_lem_2166 t gt) hw) (sum_iff_lem_44.1 k F L K j gt.1 polynomial_rings_eq_lem_2166 fr).1
    (fr.2.trans (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)))
    (sub k F L K j gt (ArtinGaloisNs1562.matrix_linear_prop_lem_232 j fr.1 gt.1) (ArtinGaloisNs1562.matrix_linear_eq_lem_10552 _ fr.1)))) polynomial_rings_iff_lem_218
  have rr : ∀ g, g ∈ CombinatoricsGraphNs470 D w → Regular2 D w g := fun g h => (ArtinGaloisNs1562.deriv_inj_iff_lem D w g).2 fun O o =>
    (artin_galois_iff_lem_86.1 h O o).imp fun _ hu => ⟨hu.1, hu.2.trans_eq (one_mul _)⟩
  refine top_unique (g.ge.trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨a, p, b, q, rfl⟩
  exact ⟨a, b, rr a p, rr b q, rfl⟩

end UniformBounds.MatrixLinearNs1860
