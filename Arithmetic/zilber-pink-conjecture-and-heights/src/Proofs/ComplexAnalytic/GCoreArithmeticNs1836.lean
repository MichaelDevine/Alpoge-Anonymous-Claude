import Proofs.ArtinGalois.GMvpolyPolyEq
import Proofs.MatrixLinear.PureShimuraSubmoduleSubmodule14
import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct

set_option autoImplicit false
noncomputable section
namespace PureShimura.G
open Matrix MvPolynomial Filter Topology PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372 (IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934)
variable (D : PolynomialRingsNs280)

def CoreArithmeticNs1836 (y : IsPolynomialRingsEqPred490 D.n ℝ) (Q : CoreArithmeticNs1920 D.n ℂ) : Prop := (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * Q = 0 ∧ ∃ u, Q * u = D.mvpoly_poly_coeff_ne_zero_lem y
def core_arithmetic_eq_lem_23704 {n m : ℕ} (c : Option (Fin m) × Option (Fin m) → CoreArithmeticNs1920 n ℂ) (η : Fin m → ℂ) : CoreArithmeticNs1920 n ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
def schemesCurvesDef_798 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (h : MvPolynomial κ ℂ) (y : A) (o : Option κ) : ℂ :=
  o.elim (eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ y) h)⁻¹ (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ y)
def CoreArithmeticNs3754 (M : ℕ) (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∃ U y, D.ArtinGaloisNs1668 U y ∧ S = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)

def CoreArithmeticNs1694 : Prop := IsZetaLseriesLtPred2 fun D _ κ _ θ => ∀ c : ComplexAnalyticNs30 D, ∀ y₁ ∈ D.X, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ)
  (H : (Fin c.N → ℂ) → CoreArithmeticNs1920 D.n ℂ) (X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ) (a : Fin c.N → Option κ → MvPolynomial (Option κ) ℂ)
  (B : Fin c.N → CoreArithmeticNs1920 D.n (MvPolynomial (Option κ) ℂ)), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
  (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧
  (∀ z, (∀ f, (∀ y ∈ D.X, eval (θ y) h ≠ 0 → eval (schemesCurvesDef_798 θ c₀ h y) f = 0) → eval z f = 0) →
    ∃ y ∈ D.X, eval (θ y) h ≠ 0 ∧ schemesCurvesDef_798 θ c₀ h y = z) ∧
  ∀ v ∈ c.Ω, eval (θ (c.pt v)) h ≠ 0 → θ (c.pt v) c₀ ≠ 0 ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
    D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * H v * D.mvpoly_poly_coeff_ne_zero_lem (c.pt v) = H v * D.mvpoly_poly_coeff_ne_zero_lem (c.pt v) ∧ D.mvpoly_poly_coeff_ne_zero_lem (c.pt v) * (H v)⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = (H v)⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ ∧
    (∀ z, ∃ r : Fin c.N → ℂ, z = ∑ k, r k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => schemesCurvesDef_798 θ c₀ h (c.pt v) o) v (X k v) = eval (schemesCurvesDef_798 θ c₀ h (c.pt v)) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((B k).map (eval (schemesCurvesDef_798 θ c₀ h (c.pt v))) * H v) p q
def IsMatrixEventuallyPred2 : Prop := IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ (c : ComplexAnalyticNs30 D) W W' (c₀ : κ) U y, MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W →
  MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W' → ¬ W ⊆ W' → (∀ x ∈ D.X, x ∉ W' → θ x c₀ ≠ 0) → D.ArtinGaloisNs1668 U y →
  W ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ (j : Fin (MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W) → κ)
    (s : (Fin (MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W) → ℂ) → Fin c.N → ℂ), AnalyticAt ℂ s 0 ∧ s 0 ∈ c.Ω ∧ c.pt (s 0) ∉ W' ∧
    ∀ᶠ τ in 𝓝 0, c.pt (s τ) ∈ W ∩ arithmeticAction γ '' D.submoduleAbsDef U y ∧
      ∀ i, MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt (s τ)) (j i) = MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt (s 0)) (j i) + τ i
def IsComplexAnalyticExistsPred76 : Prop := ∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs30 D) U y₁, D.ArtinGaloisNs1668 U y₁ → ∃ (q : _ → CoreArithmeticNs1920 D.n ℂ) (η : (Fin c.N → ℂ) → Fin (D.finrankDef_12 U y₁) → ℂ)
  (R : (Fin c.N → ℂ) → CoreArithmeticNs1920 D.n ℂ), (∀ y ∈ D.X, ∀ z, CoreArithmeticNs1836 D y (core_arithmetic_eq_lem_23704 q z) → y ∈ D.submoduleAbsDef U y₁) ∧ ∀ v ∈ c.Ω, AnalyticAt ℂ η v ∧
    (∀ i i', AnalyticAt ℂ (fun v => R v i i') v) ∧ (c.pt v ∈ D.submoduleAbsDef U y₁ → (1 - D.mvpoly_poly_coeff_ne_zero_lem (c.pt v)) * core_arithmetic_eq_lem_23704 q (η v) = 0 ∧
      core_arithmetic_eq_lem_23704 q (η v) * R v * D.mvpoly_poly_coeff_ne_zero_lem (c.pt v) = D.mvpoly_poly_coeff_ne_zero_lem (c.pt v))
def IsComplexAnalyticMemPred : Prop := ∀ (D : PolynomialRingsNs280) (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (Q : ℂ → CoreArithmeticNs1920 D.n ℂ) (a : ℕ), D.ArtinGaloisNs2220 y → MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 Q) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, CoreArithmeticNs1836 D (y t) (Q t)) → IsMvpolyPolyMatrixExistsPred142 a (artinGaloisDef_934 Q) → IsMvpolyPolyMatrixExistsPred142 a fun t => D.co D.y₀ (y t)
def MvpolyPolyStruct108 : Prop := IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ U, ∃ (𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ)) (m : ℕ),
  (∀ y, D.ArtinGaloisNs1668 U y → D.finrankDef_12 U y = m) ∧ ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ q)) f = 0) ↔
      ∃ y, D.ArtinGaloisNs1668 U y ∧ p ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y} ∧ q ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y))
def IsComplexAnalyticExistsPred82 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => MatrixLinearNs2372.F.IsAbsExistsPred300 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (CoreArithmeticNs3754 D M) ∧
  ∀ W (𝒞 : Set (Set (IsPolynomialRingsEqPred490 D.n ℝ))), MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W → 𝒞.Countable →
    (∀ Z ∈ 𝒞, MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def IsMvpolyPolyIdealExistsPred162 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ V, MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V → ∃ 𝒰 : Set (MatrixLinearNs1520 D.n), 𝒰.Finite ∧
  ∀ W, MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (CoreArithmeticNs3754 D M) V W → ∃ U ∈ 𝒰, ∃ y, D.ArtinGaloisNs1668 U y ∧
    IsLeast {S | CoreArithmeticNs3754 D M S ∧ W ⊆ S} (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y))
def IsPolynomialRingsEqPred1378 : Prop := IsMatrixLinearExistsPred448 → IsDiffExistsPred10 → CoreArithmeticNs1694 → IsMatrixEventuallyPred2 → IsComplexAnalyticExistsPred76 → IsComplexAnalyticMemPred → MvpolyPolyStruct108 → IsComplexAnalyticExistsPred82 → MatrixLinearNs1428 → ArtinGaloisStruct436 → F.CanonicalHeights → F.PolynomialRingsNs2336 → IsMvpolyPolyIdealExistsPred162
def IsConvexMeasureEqPred224 : Prop := IsConvexMeasureEqPred2 → MatrixLinearNs1428 → ArtinGaloisStruct436 → MvpolyPolyCoeffStruct26 → IsComplexAnalyticMemPred → IsComplexAnalyticExistsPred82 → IsMvpolyPolyIdealExistsPred162 → MeasurableExpAbsStruct

end PureShimura.G
