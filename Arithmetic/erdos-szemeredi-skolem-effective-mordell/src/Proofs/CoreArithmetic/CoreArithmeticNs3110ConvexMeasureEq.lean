import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq

namespace Arithmetic2.AbelianHeights.Dual.CoreArithmeticNs3110

open CoreArithmeticNs2522 CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem convex_measure_eq_lem_5580 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (a : V (Fin g))
    (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_362 M Ω (CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a) b = ex (-(artinGaloisDef_132 a.1 ⬝ᵥ CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a)) * coreArithmeticDef_2526 b * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) a := by
  have e := congrFun (matrix_linear_eq_lem_2634 (P := (Ω, CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a)) h b) (.inl (.inl true))
  simp only [derivAbsDef_20, derivAbsDef_14, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixDef_430,
    matrixAbsDef_4, one_mul] at e
  rw [e, sum_eq_lem_754 h.1, mul_mul_mul_comm, ← matrix_linear_eq_lem_4958, neg_add_cancel, matrix_linear_ne_zero_lem_322, one_mul]

theorem core_arithmetic_eq_of_matrix_lem_534 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (w : Fin g → ℂ) (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_362 M Ω ((M : ℂ) • w) b = coreArithmeticDef_2526 b * abelianHeightsDef_556 M Ω w b := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := P.surjective w
  rw [hP]
  have e₁ : (M : ℂ) • CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a = CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω ((M : ℝ) • a) := by
    rw [matrix_linear_eq_lem_5394, Complex.ofReal_natCast]
  have e₂ : mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) ((M : ℝ) • a) = suppCoeffDef M Ω a b := rfl
  rw [e₁, convex_measure_eq_lem_5580 h, e₂, MatrixLinearNs1282.complex_analytic_eq_lem_190 h, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, matrix_linear_eq_lem_558,
    matrix_linear_eq_lem_5394, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_natCast]
  have e₃ : ex (-((M : ℂ) * ((M : ℂ) * (artinGaloisDef_132 a.1 ⬝ᵥ CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a)))) * ex ((M : ℂ) ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a)) = 1 := by
    rw [← matrix_linear_eq_lem_4958, show -((M : ℂ) * ((M : ℂ) * (artinGaloisDef_132 a.1 ⬝ᵥ CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a))) + (M : ℂ) ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a) = 0 by ring,
      matrix_linear_ne_zero_lem_322]
  linear_combination (coreArithmeticDef_2526 b * abelianHeightsDef_556 M Ω (CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a) b) * e₃

private theorem deriv_ne_zero_lem_50 (h : ComplexAnalyticNs28 f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : ComplexAnalyticNs28 (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.deriv_eq_zero_fld z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem core_arithmetic_iff_lem_724 {c : ℂ} (hc : c ≠ 0) (z : Fin g → ℂ) :
    z ∈ Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c) ↔ c⁻¹ • z ∈ Λ := by
  simp only [AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · exact fun hz => ⟨_, hz, smul_inv_smul₀ hc z⟩

private theorem core_arithmetic_eq_lem_2422 (h : ComplexAnalyticNs28 f Λ) {c : ℂ} (hc : c ≠ 0) :
    ComplexAnalyticNs28 (fun z => f (c⁻¹ • z)) (Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c)) := by
  refine ⟨h.differentiable.comp (by fun_prop), fun z => h.ne_zero _, fun z t a k => ?_,
    fun z w => ?_, ?_⟩
  · have d : fderiv ℂ (fun z => f (c⁻¹ • z)) z t = fderiv ℂ f (c⁻¹ • z) (c⁻¹ • t) := by
      have hd : HasFDerivAt (fun z => f (c⁻¹ • z))
          ((fderiv ℂ f (c⁻¹ • z)).comp (c⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
        (h.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c⁻¹)
      rw [hd.fderiv]
      rfl
    have := h.deriv_eq_zero_fld _ _ a (d.symm.trans k)
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hc)
  · rw [h.fibre, core_arithmetic_iff_lem_724 hc, smul_sub]
  · obtain ⟨K, hK, hK'⟩ := h.compact
    refine ⟨(c • ·) '' K, hK.image (continuous_const_smul c), fun z => ?_⟩
    obtain ⟨w, hw, hzw⟩ := hK' (c⁻¹ • z)
    exact ⟨c • w, ⟨w, hw, rfl⟩, (core_arithmetic_iff_lem_724 hc _).2 (by rwa [smul_sub, inv_smul_smul₀ hc])⟩

def IsMatrixMatrixIffPred (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : AddSubgroup (Fin g → ℂ) :=
  (matrixMatrixDef_12 τ).map (DistribSMul.toAddMonoidHom (Fin g → ℂ) (M : ℂ))

theorem core_arithmetic_iff_of_matrix_lem_6 {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) :
    z ∈ IsMatrixMatrixIffPred τ M ↔ MatrixLinearNs2484 τ M z := by
  simp only [IsMatrixMatrixIffPred, AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply, matrixMatrixDef_12,
    AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply, MatrixLinearNs2484, Dual.convex_measure_exists_lem_240]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem tor {τ : Matrix (Fin g) (Fin g) ℂ} (hM : 0 < M) (hE : Even M) (hτ : SchemesCurvesNs270 τ) :
    PolynomialRingsNs410.WittSubspaceNs24 (algebraMap ArtinGaloisStruct462 ℂ) (IsMatrixMatrixIffPred τ M) (matrixDef_362 M τ) := by
  have s : MatrixLinearNs1282 τ := hτ.1
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let L : (MatrixLinearNs1568 (Fin g) M → ℂ) ≃L[ℂ] (MatrixLinearNs1568 (Fin g) M → ℂ) :=
    .piCongrRight fun b => .unitsEquivAut ℂ (Units.mk0 (coreArithmeticDef_2526 b) (matrix_linear_ne_zero_lem_362 _))
  have hf : (fun z => (L ∘ abelianHeightsDef_556 M τ) ((M : ℂ)⁻¹ • z)) = matrixDef_362 M τ := by
    funext z b
    conv_rhs => rw [← smul_inv_smul₀ M₀ z]
    rw [core_arithmetic_eq_of_matrix_lem_534 s]
    exact mul_comm _ _
  have E : ComplexAnalyticNs28 (matrixDef_362 M τ) (IsMatrixMatrixIffPred τ M) := by
    rw [← hf]
    exact core_arithmetic_eq_lem_2422 (deriv_ne_zero_lem_50 (core_arithmetic_eq_lem_1250 s hE hM.ne') L) M₀
  refine ⟨E.differentiable, E.ne_zero, E.fibre, E.deriv_eq_zero_fld, E.compact, fun z n n₀ hz => ?_⟩
  obtain ⟨m, hm⟩ := (core_arithmetic_iff_of_matrix_lem_6 _).1 hz
  obtain ⟨y, κ, hκ⟩ := hτ.2 M (fun j => (M * m j : ℚ) / n) hM
  refine ⟨κ, y, ?_⟩
  have hz' : z = Dual.convex_measure_exists_lem_240 τ (fun j => (M * m j : ℚ) / n) := by
    have n₀' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [← inv_smul_smul₀ n₀' z, Nat.cast_smul_eq_nsmul ℂ, hm]
    simp only [Dual.convex_measure_exists_lem_240, ← mulVec_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hz']
  exact hκ

end Arithmetic2.AbelianHeights.Dual.CoreArithmeticNs3110
