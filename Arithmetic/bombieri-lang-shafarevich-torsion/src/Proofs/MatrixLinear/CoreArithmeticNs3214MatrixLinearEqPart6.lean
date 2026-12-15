import Proofs.CoreArithmetic.CoreArithmeticNs3214PolynomialRingsEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3214Hat
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs2578
variable {n : ℕ}

theorem matrix_linear_eq_lem_1060 (A : E n →L[ℝ] E n) {g : CoreArithmeticNs1920 n} (h : g.PosSemidef) : (pull A g).PosSemidef := by
  have e : (matrix_linear_eq_lem_128 A)ᵀ = ((matrix_linear_eq_lem_128 A).map (starRingEnd ℂ))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [pull, e]
  exact h.conjTranspose_mul_mul_same _

theorem diff_matrix_eq_lem_2 {g g' : CoreArithmeticNs1920 n} (h : g.PosSemidef) (h' : g'.PosDef) {ε : ℝ} (hε : 0 < ε) : (g + (ε : ℂ) • g').PosDef :=
  Matrix.PosDef.posSemidef_add h (h'.smul (by exact_mod_cast hε))

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {φ ψ : E n → ℂ} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (a : ℂ) (k : Fin n) :
    polynomialRingsDef_2 k (fun z => φ z + a * ψ z) y = polynomialRingsDef_2 k φ y + a * polynomialRingsDef_2 k ψ y ∧
      core_arithmetic_eq_zero_lem_70 k (fun z => φ z + a * ψ z) y = core_arithmetic_eq_zero_lem_70 k φ y + a * core_arithmetic_eq_zero_lem_70 k ψ y := by
  have e : fderiv ℝ (fun z => φ z + a * ψ z) y = fderiv ℝ φ y + a • fderiv ℝ ψ y :=
    (hφ.hasFDerivAt.add (hψ.hasFDerivAt.const_mul a)).fderiv
  simp only [polynomialRingsDef_2, core_arithmetic_eq_zero_lem_70, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem matrix_linear_eq_lem_12166 {g g' : E n → CoreArithmeticNs1920 n} {θ θ' : E n → Fin n → ℂ} {y : E n} (p : IsConvexMeasureEventuallyPred24 g θ y) (p' : IsConvexMeasureEventuallyPred24 g' θ' y) (a : ℂ) :
    IsConvexMeasureEventuallyPred24 (fun z => g z + a • g' z) (fun z => θ z + a • θ' z) y := by
  filter_upwards [p, p'] with z q q'
  have d := fun j k => matrix_linear_prop_of_mvpoly_poly_lem_16 (((contDiffAt_pi.1 q.1) j).differentiableAt (by simp))
    (((contDiffAt_pi.1 q'.1) j).differentiableAt (by simp)) a k
  refine ⟨q.1.add (q'.1.const_smul a), fun j k => ⟨(d j k).1.trans ?_, (d j k).2.trans (Eq.trans ?_ (d k j).2.symm)⟩⟩
  · rw [(q.2 j k).1, (q'.2 j k).1]
    rfl
  · rw [(q.2 j k).2, (q'.2 j k).2]

theorem matrix_linear_prop_lem_1562 {g g' : E n → CoreArithmeticNs1920 n} {θ : E n → Fin n → ℂ} {y : E n} (p : IsConvexMeasureEventuallyPred24 g θ y) (e : g =ᶠ[𝓝 y] g') :
    IsConvexMeasureEventuallyPred24 g' θ y := by
  filter_upwards [p, e] with z q h
  rw [← h]
  exact q

theorem cont_eq_lem_74 (L : PolynomialRingsNs260) {g : E n → CoreArithmeticNs1920 n} {θ : E n → Fin n → ℂ} {y : E n} (p : IsConvexMeasureEventuallyPred24 g θ y) : ContinuousAt g y := by
  obtain ⟨m, ⟨G⟩⟩ := L.CoreArithmeticNs3954 n
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 g θ y p).self_of_nhds.1 j k).continuousAt

variable {Z X : MatrixLinearNs2890 n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c : ComplexAnalyticNs64 n Z.M} {c' : ComplexAnalyticNs64 n X.M} {z : Z.M}

theorem rep (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) :
    pull (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z)) (convexMeasureDef_610 X.g c' (core_arithmetic_eq_lem_236 ψ c c' (c z))) =
      convexMeasureDef_610 (fun z => pull (matrix_det_prod_eq_lem ψ z) (X.g (ψ z))) c (c z) := by
  rw [ArtinGaloisNs94.cont_eventually_lem_24 h.2.2.1, convexMeasureDef_610, convexMeasureDef_610, c.left_inv h.2.2.1, c'.left_inv h.2.2.2,
    ← (((C.MatrixLinearNs1222 n).1 _ (ArtinGaloisNs94.diff_det_mem_lem C h.2.1 h.2.2.2)).2.2.2.2.2 _).1, ← (((C.MatrixLinearNs1222 n).1 _ (ArtinGaloisNs94.deriv_eq_lem_288 C hψ z)).2.2.2.2.2 _).1,
    ArtinGaloisNs94.sum_eq_lem_20 C hψ h]

theorem tensorLiouvilleDef_76 (C : PolynomialRingsNs32) (P : IsDerivEqPred14) (hψ : IsPolynomialRingsEqPred4 ψ F) (hc : IsDiffMemPred c) (hz : z ∈ c.source) :
    ∃ θ, IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 (fun z => pull (matrix_det_prod_eq_lem ψ z) (X.g (ψ z))) c) θ (c z) := by
  obtain ⟨c', θ, h1, h2, h3⟩ := X.tensorLiouvilleDef_76 (ψ z)
  have h : Pair ψ c c' z := ⟨hc, h1, hz, h2⟩
  rw [← ArtinGaloisNs94.cont_eventually_lem_24 (c := c) hz] at h3
  exact ⟨_, matrix_linear_prop_lem_1562 (P n _ θ _ _ (ArtinGaloisNs94.artin_galois_prop_lem_1672 C hψ h) h3) (ArtinGaloisNs94.matrix_linear_mem_lem_1368 hz ((ArtinGaloisNs94.matrix_linear_eventually_of_cont_lem hψ.1 h).mono fun _ q => rep C hψ q))⟩

end MatrixLinearNs2578

theorem core_arithmetic_eq_lem_1856 : PolynomialRingsNs32 → IsMatrixLinearEqPred1522 → IsDerivEqPred14 → IsContDetExistsPred2 → IsContDetEqPred := fun C _ P D n Z X ψ F hψ => by
  refine ⟨fun ε hε => ⟨fun z => MatrixLinearNs2578.diff_matrix_eq_lem_2 (MatrixLinearNs2578.matrix_linear_eq_lem_1060 _ (X.pos _).posSemidef) (Z.pos z) hε, fun z => ?_⟩,
    D n Z (fun z => pull (matrix_det_prod_eq_lem ψ z) (X.g (ψ z))) fun z => ?_⟩
  · obtain ⟨c, θ, h1, h2, h3⟩ := Z.tensorLiouvilleDef_76 z
    obtain ⟨θ', h4⟩ := MatrixLinearNs2578.tensorLiouvilleDef_76 C P hψ h1 h2
    exact ⟨c, _, h1, h2, MatrixLinearNs2578.matrix_linear_prop_lem_1562 (MatrixLinearNs2578.matrix_linear_eq_lem_12166 h4 h3 ε) (Eventually.of_forall fun y => (CoreArithmeticNs2634.artin_galois_eventually_lem_68 _ _ _ c y).symm)⟩
  · obtain ⟨θ, h⟩ := MatrixLinearNs2578.tensorLiouvilleDef_76 C P hψ (Z.artin_galois_prop_lem_1672 z) (mem_chart_source _ z)
    exact ⟨_, Z.artin_galois_prop_lem_1672 z, mem_chart_source _ z, MatrixLinearNs2578.cont_eq_lem_74 C.toPolynomialRingsNs260 h⟩

end ProjectiveVarieties.CoreArithmeticNs3214
