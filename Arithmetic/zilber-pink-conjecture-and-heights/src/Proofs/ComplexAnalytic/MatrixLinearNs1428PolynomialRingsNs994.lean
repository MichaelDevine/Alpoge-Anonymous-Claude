import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428PolynomialRingsNs1822
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def PolynomialRingsNs994 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E),
  (∀ (l m n : Type) [Fintype m] (f : E → Matrix l m 𝕜) (f' : E → Matrix m n 𝕜), IsAnalyticMatrixMatrixEqPred 𝕜 f s → IsAnalyticMatrixMatrixEqPred 𝕜 f' s →
    IsAnalyticMatrixMatrixEqPred 𝕜 (fun x => f x * f' x) s ∧
      ∀ x ∈ s, ∀ v, convexMeasureDef_96 𝕜 (fun y => f y * f' y) x v = convexMeasureDef_96 𝕜 f x v * f' x + f x * convexMeasureDef_96 𝕜 f' x v) ∧
  (∀ (m n : Type) (f : E → Matrix m n 𝕜), IsAnalyticMatrixMatrixEqPred 𝕜 f s → ∀ v, IsAnalyticMatrixMatrixEqPred 𝕜 (fun x => convexMeasureDef_96 𝕜 f x v) s ∧
    ∀ x ∈ s, ∀ v', convexMeasureDef_96 𝕜 (fun y => convexMeasureDef_96 𝕜 f y v) x v' = convexMeasureDef_96 𝕜 (fun y => convexMeasureDef_96 𝕜 f y v') x v) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜), IsAnalyticMatrixMatrixEqPred 𝕜 f s →
    AnalyticOnNhd 𝕜 (fun x => (f x).det) s ∧ IsAnalyticMatrixMatrixEqPred 𝕜 (fun x => (f x).adjugate) s ∧
      ((∀ x ∈ s, (f x).det ≠ 0) → IsAnalyticMatrixMatrixEqPred 𝕜 (fun x => (f x)⁻¹) s)
def PolynomialRingsNs2000 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜) (x v : E), IsAnalyticMatrixMatrixEqPred 𝕜 f {x} → (f x).det ≠ 0 →
    convexMeasureDef_96 𝕜 (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * convexMeasureDef_96 𝕜 f x v * (f x)⁻¹) ∧
    fderiv 𝕜 (fun y => (f y).det) x v = (f x).det * ((f x)⁻¹ * convexMeasureDef_96 𝕜 f x v).trace
def IsComplexAnalyticEqPred58 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000

def ConvexMeasureNs1344 : Prop := ∀ (g : ℕ), ∀ τ ∈ absDef_314 g, IsSubmoduleEqPred8 τ (MatrixLinearNs1444 τ) ∧ IsSubmoduleMatrixEqPred (MatrixLinearNs1444 τ) ∧
  ∀ a : AbelianHeightsNs14 g ℝ, a.map ofReal * fromRows τ (1 : ArtinGaloisNs1088 g) = 0 → a = 0
def CoreArithmeticNs820 : Prop := ∀ (g : ℕ), (∀ τ ∈ absDef_314 g, sym (mvpolyPolySuppDef_10 τ) = τ) ∧ (∀ v : complexAnalyticDef_90 g, mvpolyPolySuppDef_10 (sym v) = v ∧ (sym v).IsSymm) ∧
  (∀ v ∈ ArtinGaloisNs2080 g, complexAnalyticDef_36 1 v = v) ∧ ∀ (γ : IsMultiplicativeSpectrumPoint g), ∀ v ∈ ArtinGaloisNs2080 g, (den γ.1 (sym v)).det ≠ 0 ∧ complexAnalyticDef_36 γ v ∈ ArtinGaloisNs2080 g ∧
    complexAnalyticDef_30 ℂ γ * fromRows (sym v) (1 : ArtinGaloisNs1088 g) = fromRows (sym (complexAnalyticDef_36 γ v)) (1 : ArtinGaloisNs1088 g) * den γ.1 (sym v) ∧
    ∀ γ' : IsMultiplicativeSpectrumPoint g, complexAnalyticDef_36 (γ' * γ) v = complexAnalyticDef_36 γ' (complexAnalyticDef_36 γ v)
def IsComplexAnalyticEqPred162 : Prop := ∀ (g : ℕ) (v : complexAnalyticDef_90 g), complexAnalyticDef_36 1 v = v ∧ ∀ γ : IsMultiplicativeSpectrumPoint g, (den γ.1 (sym v)).det ≠ 0 →
  AnalyticAt ℂ (complexAnalyticDef_36 γ) v ∧ sym (complexAnalyticDef_36 γ v) = arithmeticAction γ.1 (sym v) ∧
    complexAnalyticDef_30 ℂ γ * fromRows (sym v) (1 : ArtinGaloisNs1088 g) = fromRows (sym (complexAnalyticDef_36 γ v)) (1 : ArtinGaloisNs1088 g) * den γ.1 (sym v) ∧
    ∀ γ' : IsMultiplicativeSpectrumPoint g, den (γ' * γ).1 (sym v) = den γ'.1 (sym (complexAnalyticDef_36 γ v)) * den γ.1 (sym v) ∧
      complexAnalyticDef_36 (γ' * γ) v = complexAnalyticDef_36 γ' (complexAnalyticDef_36 γ v)
def IsComplexAnalyticEqPred224 : Prop := PolynomialRingsNs994 → IsComplexAnalyticEqPred162
def CoreArithmeticNs2978 : Prop := ∀ (g : ℕ), IsOpen (ArtinGaloisNs2080 g) ∧ IsAnalyticMatrixMatrixEqPred ℝ (IsAbsExistsPred380 (g := g)) (ArtinGaloisNs2080 g) ∧
  ∀ γ : IsMultiplicativeSpectrumPoint g, AnalyticOnNhd ℂ (complexAnalyticDef_36 γ) (ArtinGaloisNs2080 g) ∧ ∀ v ∈ ArtinGaloisNs2080 g, IsAbsExistsPred380 (complexAnalyticDef_36 γ v) = complexAnalyticDef_136 ℝ γ (IsAbsExistsPred380 v)
def core_arithmetic_eq_lem_11398 : Prop := PolynomialRingsNs994 → ConvexMeasureNs1344 → CoreArithmeticNs820 → CoreArithmeticNs2978
def IsComplexAnalyticMemPred12 : Prop := ∀ (g : ℕ), ∀ v ∈ ArtinGaloisNs2080 g, ∀ w : complexAnalyticDef_90 g,
  convexMeasureDef_96 ℝ IsAbsExistsPred380 v (I • w) = -(IsAbsExistsPred380 v * convexMeasureDef_96 ℝ IsAbsExistsPred380 v w) ∧ convexMeasureDef_96 ℝ IsAbsExistsPred380 v w ∈ pp (IsAbsExistsPred380 v)
def IsComplexAnalyticEqPred50 : Prop := PolynomialRingsNs994 → ConvexMeasureNs1344 → CoreArithmeticNs2978 → IsComplexAnalyticMemPred12
def IsComplexAnalyticExistsPred48 : Prop := ∀ (g : ℕ), ∃ R : MvpolyPolyStruct122 g (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g),
  (∀ γ (b : AbelianHeightsNs14 g ℤ), R.ρ γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2) ∧
  ∀ a b : AbelianHeightsNs14 g ℝ, R.matrix_fld_24 a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2
def IsComplexAnalyticEqPred330 : Prop := PolynomialRingsNs994 → ConvexMeasureNs1344 → CoreArithmeticNs820 → CoreArithmeticNs2978 → IsComplexAnalyticMemPred12 → IsComplexAnalyticExistsPred48
def IsMatrixExistsPred12 : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  (R : MvpolyPolyStruct122 g p), ∃ R' : MvpolyPolyStruct122 g (p × q), (∀ γ, R'.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧
    ∀ a, R'.matrix_fld_24 a = blockDiagonal fun _ => R.matrix_fld_24 a

def matrix_linear_iff_of_submodule_lem_24 {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) :
    Matrix p p ℝ := B * (Bᵀ * H * B)⁻¹ * Bᵀ * H
def detLogMatrixDef {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) : ℝ :=
  Real.log (Bᵀ * H * B).det
def MatrixInjStruct : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H A : Matrix p p ℝ) (B : Matrix p r ℝ), H.PosDef → (H * A).IsSymm → Function.Injective B.mulVec →
    0 ≤ (matrix_linear_iff_of_submodule_lem_24 H B * A * (1 - matrix_linear_iff_of_submodule_lem_24 H B) * A).trace ∧
    ((matrix_linear_iff_of_submodule_lem_24 H B * A * (1 - matrix_linear_iff_of_submodule_lem_24 H B) * A).trace = 0 → ∃ C : Matrix r r ℝ, A * B = B * C)
def CoreArithmeticNs124 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H K : ℂ → Matrix p p ℝ) (B : Matrix p r ℝ) (u0 : ℂ), IsAnalyticMatrixMatrixEqPred ℝ H {u0} → IsAnalyticMatrixMatrixEqPred ℝ K {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, convexMeasureDef_96 ℝ H u w = H u * convexMeasureDef_96 ℝ K u (I * w)) →
    Function.Injective B.mulVec → 0 ≤ derivDef_38 (fun u => detLogMatrixDef (H u) B) u0 ∧
    (derivDef_38 (fun u => detLogMatrixDef (H u) B) u0 = 0 → ∃ C : Matrix r r ℝ, convexMeasureDef_96 ℝ K u0 1 * B = B * C)
def artin_galois_eq_lem_4496 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → MatrixInjStruct → CoreArithmeticNs124
def DiffDerivBijStruct : Prop := (∀ (f : ℂ → ℝ) (u : ℂ), AnalyticAt ℝ f u → IsLocalMax f u → derivDef_38 f u ≤ 0) ∧
  (∀ (f f' : ℂ → ℝ) (c : ℝ) (u : ℂ), AnalyticAt ℝ f u → AnalyticAt ℝ f' u →
    derivDef_38 (fun z => f z + c * f' z) u = derivDef_38 f u + c * derivDef_38 f' u) ∧
  ∀ a u : ℂ, u ≠ a → AnalyticAt ℝ (fun t => Real.log ‖t - a‖) u ∧ derivDef_38 (fun t => Real.log ‖t - a‖) u = 0 ∧
    AnalyticAt ℝ (fun t => (‖t - a‖ ^ 2)⁻¹) u ∧ 0 < derivDef_38 (fun t => (‖t - a‖ ^ 2)⁻¹) u
def CoreArithmeticNs234 : Prop := ∀ (S : Finset ℂ) (ψ : ℂ → ℝ),
  (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ derivDef_38 f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
  (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
  (∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) →
  ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t'
def IsComplexAnalyticEqPred110 : Prop := DiffDerivBijStruct → CoreArithmeticNs234
def IsDiffOnDiffNormLePred8 : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f MatrixLinearNs4 → Set.MapsTo f MatrixLinearNs4 MatrixLinearNs4 → ∀ u ∈ MatrixLinearNs4,
  (f I).im / ackermannBound u ≤ (f u).im ∧ ‖f u - (starRingEnd ℂ) (f I)‖ ≤ ackermannBound u * (f I).im
def PolynomialRingsNs1298 : Prop := ∀ (g : ℕ), ∀ v0 ∈ ArtinGaloisNs2080 g, ∃ C : ℝ, ∀ β : ℂ → complexAnalyticDef_90 g, AnalyticOnNhd ℂ β MatrixLinearNs4 →
  Set.MapsTo β MatrixLinearNs4 (ArtinGaloisNs2080 g) → β I = v0 → ∀ u ∈ MatrixLinearNs4, ∀ i j, |IsAbsExistsPred380 (β u) i j| ≤ C * ackermannBound u ^ 3
def artin_galois_prop_lem_3006 : Prop := IsDiffOnDiffNormLePred8 → PolynomialRingsNs1298

def CoreArithmeticNs100 : Prop := ∀ (d : Type) [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (polynomial_rings_lt_lem_158 : d → ℂ) (sumDef_200 : ℂ),
  zmodDef_250 P polynomial_rings_lt_lem_158 sumDef_200 = 0 → zmodDef_250 (Polynomial.derivative P) polynomial_rings_lt_lem_158 sumDef_200 ≠ 0 → ∃ y : (d → ℂ) → ℂ, AnalyticAt ℂ y polynomial_rings_lt_lem_158 ∧
    y polynomial_rings_lt_lem_158 = sumDef_200 ∧ (∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, zmodDef_250 P w (y w) = 0) ∧ ∀ᶠ q in 𝓝 (polynomial_rings_lt_lem_158, sumDef_200), zmodDef_250 P q.1 q.2 = 0 → q.2 = y q.1
def DerivInjStruct : Prop := ∀ (κ : Type) [Fintype κ] (φ : (κ → ℂ) → κ → ℂ) (v : κ → ℂ), AnalyticAt ℂ φ v →
  Function.Injective (fderiv ℂ φ v) → ∃ ψ : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ ψ (φ v) ∧
    (∀ᶠ y in 𝓝 v, ψ (φ y) = y) ∧ ∀ᶠ z in 𝓝 (φ v), φ (ψ z) = z
def IsInjExistsPred34 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 g m)
  (Q : ComplexAnalyticNs60 d (m ⊕ e)) (polynomial_rings_lt_lem_158 : d → ℂ) (q0 : TensorLiouvilleUltraNs g e), CoreArithmeticOneNs U Q polynomial_rings_lt_lem_158 q0 → ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e,
    AnalyticAt ℂ σ polynomial_rings_lt_lem_158 ∧ σ polynomial_rings_lt_lem_158 = q0 ∧ ∀ᶠ p in 𝓝 (polynomial_rings_lt_lem_158, q0), CoreArithmeticOneNs U Q p.1 p.2 → p.2 = σ p.1
def IsComplexAnalyticEqPred98 : Prop := CoreArithmeticNs100 → DerivInjStruct → IsInjExistsPred34
def IsMvpolyPolyCompactEventuallyPred : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 g m)
  (Q : ComplexAnalyticNs60 d (m ⊕ e)) (polynomial_rings_lt_lem_158 : d → ℂ), MvPolynomial.eval polynomial_rings_lt_lem_158 Q.h ≠ 0 → ∃ K : Set (TensorLiouvilleUltraNs g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, ∀ q, CoreArithmeticOneNs U Q w q → ∃ γ ∈ U.Γ, IsAbsEqPred26 γ q ∈ K
def IsMvpolyPolyAnalyticExistsPred : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 g m)
  (Q : ComplexAnalyticNs60 d (m ⊕ e)) (polynomial_rings_lt_lem_158 : d → ℂ), MvPolynomial.eval polynomial_rings_lt_lem_158 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → TensorLiouvilleUltraNs g e) × Set (TensorLiouvilleUltraNs g e)), 𝓑.Finite ∧
      (∀ w ∈ ball polynomial_rings_lt_lem_158 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball polynomial_rings_lt_lem_158 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball polynomial_rings_lt_lem_158 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, CoreArithmeticOneNs U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball polynomial_rings_lt_lem_158 r, ∀ q, CoreArithmeticOneNs U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, IsAbsEqPred26 γ q ∈ b.2
def IsComplexAnalyticEqPred8 : Prop := IsInjExistsPred34 → IsMvpolyPolyCompactEventuallyPred → IsMvpolyPolyAnalyticExistsPred
def SchemesCurvesNs34 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 g m)
  (Q : ComplexAnalyticNs60 d (m ⊕ e)), AnalyticMvpolyPolyStruct Q.h (IsMvpolyPolyAbsEventuallyPred U Q) U.Γ
def IsComplexAnalyticEqPred4 : Prop := IsComplexAnalyticEqPred162 → IsInjExistsPred34 → IsMvpolyPolyAnalyticExistsPred → SchemesCurvesNs34
def MvpolyPolyAbsStruct10 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ), h ≠ 0 →
  IsConnected {w : d → ℂ | MvPolynomial.eval w h ≠ 0}
def MatrixStruct112 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ p ∈ S,
    ∃ h_step_hyp_34788 ≤ Γ, AnalyticMvpolyPolyStruct h (connectedComponentIn S p) h_step_hyp_34788
def IsComplexAnalyticEqPred178 : Prop := IsComplexAnalyticEqPred162 → MatrixStruct112
def MatrixZmodStruct : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def IsComplexAnalyticEqPred190 : Prop := MvpolyPolyAbsStruct10 → MatrixZmodStruct
def CardZmodStruct : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → ∀ F : WittSubspaceNs134 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ polynomial_rings_lt_lem_158 σ, ContinuousAt σ polynomial_rings_lt_lem_158 ∧ ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def IsComplexAnalyticEqPred226 : Prop := IsComplexAnalyticEqPred162 → CardZmodStruct
def IsMvpolyPolyAbsNeZeroPred4 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def IsComplexAnalyticEqPred244 : Prop := IsComplexAnalyticEqPred162 → IsMvpolyPolyAbsNeZeroPred4
def IsMvpolyPolyAnalyticExistsPred2 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f MatrixLinearNs4 →
    (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ MatrixLinearNs4, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → TensorLiouvilleUltraNs g e, AnalyticOnNhd ℂ β MatrixLinearNs4 ∧ β u0 = q ∧ ∀ u ∈ MatrixLinearNs4, (f u, β u) ∈ S
def IsComplexAnalyticEqPred238 : Prop := IsComplexAnalyticEqPred162 → IsMvpolyPolyAbsNeZeroPred4 → IsMvpolyPolyAnalyticExistsPred2
end MatrixLinearNs2372.MatrixLinearNs1428
