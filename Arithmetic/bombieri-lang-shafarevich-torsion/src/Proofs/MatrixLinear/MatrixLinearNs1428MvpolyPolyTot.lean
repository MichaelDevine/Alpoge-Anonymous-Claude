import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428Lift
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def mvpoly_poly_tot_deg_exists_lem {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) : Subalgebra ℚ (Γ → ℚ) :=
  Algebra.adjoin ℚ (Set.range fun (x : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) γ => ((π γ).1 x.1 x.2 : ℚ))
def ArtinGaloisNs2264 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) : Prop := ∀ 𝓕 : Set (Γ → ℚ), 𝓕.Finite → 𝓕 ⊆ mvpoly_poly_tot_deg_exists_lem π →
  ∃ (s : Finset Γ) (t : Γ → ℚ), ∑ δ ∈ s, t δ = 1 ∧ ∀ f ∈ 𝓕, ∀ γ, ∑ δ ∈ s, t δ * f (γ * δ) = ∑ δ ∈ s, t δ * f δ
def IsSumExistsPred90 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (R : Type) [Field R] (a : AbelianHeightsNs14 g R) : Prop :=
  ∃ (s : Finset Γ) (t : Γ → R), a = ∑ γ ∈ s, t γ • (complexAnalyticDef_30 R (π γ) - 1) ∧
    ∀ b : AbelianHeightsNs14 g R, a * b - b * a = ∑ γ ∈ s, t γ • (complexAnalyticDef_136 R (π γ) b - b)
def PolynomialRingsNs216 {g : ℕ} (v : complexAnalyticDef_90 g) : AbelianHeightsNs14 g ℝ := -(Matrix.J (Fin g) ℝ * IsAbsExistsPred380 v)
def card_iff_lem_18 {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

def ArtinGaloisNs3144 : Prop := ∀ g : ℕ, (∃ R : MvpolyPolyStruct122 g (PolynomialRingsNs1822 g), (∀ γ, R.ρ γ = γ.1) ∧ (∀ a, R.matrix_fld_24 a = a) ∧ ∀ v, mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v) = PolynomialRingsNs216 v) ∧
  ∃ R : MvpolyPolyStruct122 g Unit, (∀ γ, R.ρ γ = 1) ∧ ∀ a, R.matrix_fld_24 a = 0
def IsMatrixLinearEqPred1760 : Prop := PolynomialRingsNs994 → ConvexMeasureNs1344 → CoreArithmeticNs2978 → IsComplexAnalyticMemPred12 → ArtinGaloisNs3144
def ComplexAnalyticNs108 : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (R : MvpolyPolyStruct122 g p),
  (∀ R' : MvpolyPolyStruct122 g q, (∃ Z : MvpolyPolyStruct122 g (p ⊕ q), (∀ γ, Z.ρ γ = fromBlocks (R.ρ γ) 0 0 (R'.ρ γ)) ∧
      ∀ a, Z.matrix_fld_24 a = fromBlocks (R.matrix_fld_24 a) 0 0 (R'.matrix_fld_24 a)) ∧
    ∃ Z : MvpolyPolyStruct122 g (p × q), ∀ γ, Z.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R'.ρ γ)) ∧
  ∃ Z : MvpolyPolyStruct122 g (p × q), (∀ γ, Z.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧ (∀ a, Z.matrix_fld_24 a = blockDiagonal fun _ => R.matrix_fld_24 a) ∧
    ∀ A, mvpolyPolyMatrixDef_12 Z.Hp A = blockDiagonal fun _ => mvpolyPolyMatrixDef_12 R.Hp A
def IsArtinGaloisEqPred492 : Prop := CoreArithmeticNs2978 → ComplexAnalyticNs108
def IsPolynomialRingsEqPred18 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (𝓕 : Set (Γ → ℚ)), 𝓕.Finite → 𝓕 ⊆ mvpoly_poly_tot_deg_exists_lem π →
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : MvpolyPolyStruct122 g p), ∀ f ∈ 𝓕, ∃ a : p → p → ℚ,
    ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
def IsMatrixLinearEqPred1878 : Prop := ArtinGaloisNs3144 → ComplexAnalyticNs108 → IsPolynomialRingsEqPred18
def IsMvpolyPolyDerivEventuallyPred2 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → ∀ φ : WittSubspaceNs134 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → WittSubspaceNs134 G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def IsComplexAnalyticEqPred60 : Prop := CardZmodStruct → IsMvpolyPolyDerivEventuallyPred2
def CoreArithmeticNs3092 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ (g : ℕ) (X : ConvexMeasureNs2114 S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : MvpolyPolyStruct122 g p) (K : Submodule ℚ (p → ℚ)),
    (∀ γ : Γ, ∀ x ∈ K, (R.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K) → ∃ P : Matrix p p ℝ, P * P = P ∧
      (∀ y, P *ᵥ y = y ↔ y ∈ Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ)))) ∧
      (∀ q ∈ S, (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (X.pr q.2.1)) * P).IsSymm) ∧ ∀ γ : Γ, P * card_iff_lem_18 (R.ρ (X.π γ)) = card_iff_lem_18 (R.ρ (X.π γ)) * P
def IsConvexMeasureEqPred166 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → CoreArithmeticNs2978 → ContStruct10 → MatrixLinearNs2844 → IsMvpolyPolyDerivEventuallyPred2 → CoreArithmeticNs3092
def IsMvpolyPolyEqPred84 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ (g : ℕ) (X : ConvexMeasureNs2114 S Γ g), ArtinGaloisNs2264 X.π
def IsMatrixLinearEqPred1866 : Prop := ComplexAnalyticNs108 → IsPolynomialRingsEqPred18 → CoreArithmeticNs3092 → IsMvpolyPolyEqPred84
def IsMvpolyPolySubmoduleMemPred : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ (g : ℕ) (X : ConvexMeasureNs2114 S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : MvpolyPolyStruct122 g p), ∀ q ∈ S, ∀ q' ∈ S, R.matrix_fld_24 (IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1)) ∈
      Submodule.span ℝ (Set.range fun γ : Γ => card_iff_lem_18 (R.ρ (X.π γ)) - 1)
def IsMatrixLinearEqPred672 : Prop := ArtinGaloisNs3144 → ComplexAnalyticNs108 → MatrixLinearNs2844 → IsMvpolyPolySubmoduleMemPred
def IsSubmoduleIffPred6 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ (g : ℕ) (X : ConvexMeasureNs2114 S Γ g),
    (∀ q ∈ S, ∀ q' ∈ S, IsSumExistsPred90 X.π ℝ (IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1))) ∧
    ∀ 𝔫, PolynomialRingsPolyNs ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → ∀ a ∈ 𝔫, IsSumExistsPred90 X.π ℚ a
def IsMatrixLinearEqPred1704 : Prop := IsComplexAnalyticExistsPred48 → ArtinGaloisNs3144 → ComplexAnalyticNs108 → IsDiffOnDiffCompactExistsPred2 → IsMvpolyPolySubmoduleMemPred → IsSubmoduleIffPred6
def TorsionPoints : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g), ∀ f ∈ mvpoly_poly_tot_deg_exists_lem π, (fun γ => f γ⁻¹) ∈ mvpoly_poly_tot_deg_exists_lem π ∧
  (∀ δ δ', (fun γ => f (δ * γ * δ')) ∈ mvpoly_poly_tot_deg_exists_lem π) ∧ ∃ (n : ℕ) (u w : Fin n → Γ → ℚ),
    (∀ k, u k ∈ mvpoly_poly_tot_deg_exists_lem π ∧ w k ∈ mvpoly_poly_tot_deg_exists_lem π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ
def IsSubmoduleSumMemPred : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (𝒩 : Submodule ℚ (Γ → ℚ)) (ι : Type) [Fintype ι]
  (m t : ι → Γ → ℚ), (∀ f ∈ mvpoly_poly_tot_deg_exists_lem π, ∀ n ∈ 𝒩, f * n ∈ 𝒩) → (∀ n ∈ 𝒩, ∀ δ, (fun γ => n (γ * δ)) ∈ 𝒩) →
    (∀ a, m a ∈ mvpoly_poly_tot_deg_exists_lem π ∧ ∀ δ, (fun γ => t a (γ * δ) - t a γ) ∈ 𝒩) → (fun γ => ∑ a, m a γ * t a γ) ∈ 𝒩 →
    ∀ δ, (fun γ => ∑ a, m a δ * t a γ) ∈ 𝒩
def IsMatrixLinearEqPred814 : Prop := TorsionPoints → IsSubmoduleSumMemPred
def IsMvpolyPolyMemPred12 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ (g : ℕ) (X : ConvexMeasureNs2114 S Γ g) 𝔫,
    PolynomialRingsPolyNs ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → (∀ a ∈ 𝔫, a ∈ matrix_linear_exists_lem_284 (𝔫 : Set (AbelianHeightsNs14 g ℚ))) ∧
      ∀ γ : Γ, ∀ a ∈ 𝔫, complexAnalyticDef_136 ℚ (X.π γ) a ∈ 𝔫
def IsMatrixLinearEqPred1604 : Prop := ConvexMeasureNs1344 → CoreArithmeticNs2978 → IsComplexAnalyticMemPred20 → MatrixLinearNs2338 → IsMvpolyPolyLePred62 → IsMvpolyPolyMemPred12

end OptimalSubvarieties.MatrixLinearNs1428
