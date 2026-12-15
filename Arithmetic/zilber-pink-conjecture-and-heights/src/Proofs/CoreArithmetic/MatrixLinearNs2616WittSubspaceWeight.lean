import Proofs.PolynomialRings.PolynomialRingsNs1434WittSubspaceNs26

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832
open PolynomialRingsNs1434 (MatrixLinearNs2076 CoreArithmeticNs3880 IsCombinatoricsGraphIffPred22 submoduleMatrixDef IsCardExistsPred16 IsPrimeValExistsPred12 IsLinearRecurrenceNePred TensorLiouvilleNs176)
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 mvpoly_poly_eq_lem_4)

def WittSubspaceWeightNs10 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ 𝓗 δ s Φ x I τ (Δ : Subgroup T.G), CoreArithmeticNs3880 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → PolynomialRingsNs1260 s δ Φ → s • δ • x = x →
  IsMvpolyPolyPropPred34 m V x I τ → m.WittSubspaceNs42 AlgebraicNumbers x → CoreArithmeticNs3878 m V Δ x → (∀ η ∈ Δ, ∃ η', CoreArithmeticNs2718 m V (.zpowers η) ∧ CoreArithmeticNs2718 m V (.zpowers η') ∧ η' * δ * η⁻¹ ∈ 𝓗 ∧
    MatrixLinearNs2076 m V p (η • x) (η' • x)) → CoreArithmeticNs3758 m V p s δ Φ x I τ ∧ ∀ w, ConvexMeasureNs1494 m V τ w → ∃ j, ∃ h ∈ m.A V ⊤, T.PolynomialRingsNs64 j h ∧ V.valuation (T.ev x h) = 1 ∧
      ∀ y, V.valuation (T.ev y h) = 1 → ArtinGaloisNs2186 m V w (m.Γ ⊓ val_lt_lem_128 δ m.Γ) y → m.ArtinGaloisNs1088 V (s • δ • y) ∧ PolynomialRingsNs1660 m V Φ (m.Γ ⊓ val_lt_lem_128 δ m.Γ) y
def UniformBounds : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ 𝓗 δ s Φ x I τ, CoreArithmeticNs3880 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → CoreArithmeticNs3758 m V p s δ Φ x I τ →
  ∃ (j : ℕ) (h : m.A V ⊤), T.PolynomialRingsNs64 j h.1 ∧ h ∉ m.coreArithmeticDef_62 V ⊤ ∧ ∀ y, m.ArtinGaloisNs1088 V y → V.valuation (T.ev y h.1) = 1 →
    ∃ γ ∈ m.Γ, MatrixLinearNs2076 m V p y ((δ * γ) • y) ∧ ∀ β ∈ 𝓗, MatrixLinearNs2076 m V p y (β • y) → β * (δ * γ)⁻¹ ∈ m.Γ
section
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (p : ℕ)
def PolynomialRingsNs546 (δ : T.G) (x y : T.X) : Prop := ∀ σ Ψ A, IsCoeffExistsPred14 V p σ → CombinatoricsGraphNs800 m σ Ψ A x → ConvexMeasureSitesNs m A → m.SchemesCurvesNs856 V A → ∃ γ ∈ m.Γ ⊓ val_lt_lem_128 δ m.Γ, ∀ y',
  T.CombinatoricsGraphNs820 σ Ψ A (γ • y) y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev (γ • y) f) - T.ev (γ • y) f ^ p) < 1) →
    ∃ t : ℂˣ, m.MatrixLinearNs774 V A (t • δ • γ • y) y'
end
def IsCoreArithmeticExistsPred24 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ 𝓗 δ s Φ x I τ s' Φ' y I' τ', CoreArithmeticNs3880 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → CoreArithmeticNs3758 m V p s δ Φ x I τ →
  PolynomialRingsNs1260 s' δ Φ' → IsMvpolyPolyPropPred34 m V y I' τ' → (∃ u : PolynomialRingsNs8 T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.ArtinGaloisNs1088 V (t • δ • y) ∧
    ∀ i, CoreArithmeticNs3798 V (u * τ' (Φ' (m.z i)) - τ' (m.z i) ^ p)) → PolynomialRingsNs546 m V p δ x y

def IsCoreArithmeticEqPred1428 : Prop := N.PolynomialRingsMapsNs → IsFinrankNcardAbsLePred8 → matrixMatrixDef_282 → IsPrimeNePred12 → IsCardExistsPred16
def IsMatrixLinearMemPred92 : Prop := IsPolynomialRingsPropPred60 fun D _ M T o m => ∀ c 𝔱, ContainsSpecialLinear D c 𝔱 → ComplexAnalyticNs6 fun p v => ∀ δ, SchemesCurvesNs588 v c 𝔱 (o.mat δ) →
  o.mat δ ∈ submoduleMatrixDef D p M (o.mat δ) ∧ CoreArithmeticNs3880 m.Γ (o.mat ⁻¹' submoduleMatrixDef D p M (o.mat δ)) (2 * p ^ T.n)
def IsCoreArithmeticEqPred488 : Prop := F.CanonicalHeights → IsCardExistsPred16 → IsMatrixLinearMemPred92
def IsAbsExistsPred366 : Prop := IsPolynomialRingsPropPred60 fun D C M _ o m => ∀ c 𝔱, ContainsSpecialLinear D c 𝔱 → CombinatoricsGraphNs544 C c 𝔱 → ComplexAnalyticNs6 fun p v => ∀ δ η x (d : ℕ), SchemesCurvesNs588 v c 𝔱 (o.mat δ) →
  o.pr x = c → m.WittSubspaceNs42 AlgebraicNumbers x → d.Coprime p → ArtinGaloisNs3002 D D d (o.mat η) → m.ArtinGaloisNs1088 v.V (η • x) → ∃ η', ArtinGaloisNs3002 D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ submoduleMatrixDef D p M (o.mat δ) ∧ MatrixLinearNs2076 m v.V p (η • x) (η' • x)
def IsConvexMeasureEqPred46 : Prop := MatrixLinearNs806.MatrixLinearNs14 → IsZetaLseriesExistsPred2 → IsCardExistsPred16 → IsPrimeValExistsPred12 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsAbsExistsPred366
def MatrixLinearStruct122 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) c 𝔱, ContainsSpecialLinear D c 𝔱 → ComplexAnalyticNs6 fun _ v => ∀ δ, SchemesCurvesNs588 v c 𝔱 δ →
  CoreArithmeticNs3762.Stab v C 1 {β | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = matrixMatrixDef_106 γ'.1 * (δ * matrixMatrixDef_106 γ.1)}
def IsMatrixLinearEqPred704 : Prop := F.CanonicalHeights → MatrixLinearNs806.MatrixLinearNs14 → IsZetaLseriesExistsPred2 → IsMatrixLinearEqPred1402 → IsCardExistsPred16 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsPrimeNePred12 → MatrixLinearStruct122
def IsPrimeIffPred28 : Prop := IsPolynomialRingsPropPred60 fun _ C M _ o m => M = 3 → ∀ p (v : CoreArithmeticNs226 p) x x', p.Prime → m.ArtinGaloisNs1088 v.V x →
  (MatrixLinearNs2076 m v.V p x x' ↔ PolynomialRingsNs1434.IsValLtPred4 v C (o.pr x) (o.pr x'))
def IsMatrixLinearEqPred1208 : Prop := IsMatrixLinearEqPred320 fun _ C c 𝔱 M T o m => M = 3 → ComplexAnalyticNs6 fun p v => ∀ δ x y i, SchemesCurvesNs588 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.ArtinGaloisNs1088 v.V y → PolynomialRingsNs546 m v.V p δ x y → CoreArithmeticNs3762.MatrixLinearNs718 v C (o.mat δ) (o.pr y)
def IsCoreArithmeticEqPred630 : Prop := F.CanonicalHeights → MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.IsMatrixLinearLtPred → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsCoprimeIffPred → MeasurableAbsStruct → IsCoprimeEqPred → IsMatrixLinearEqPred1208
def IsPolynomialRingsEqPred494 : Prop := WittSubspaceWeightNs10 → IsMatrixLinearMemPred92 → IsAbsExistsPred366 → IsLinearRecurrenceNePred → IsMvpolyPolyValIffPred2 → IsCoprimeExistsPred16 → IsCoprimeMemPred6 → IsPrimeLePred38
def IsPolynomialRingsEqPred540 : Prop := ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 → AbsStruct34 → UniformBounds → IsCoreArithmeticExistsPred24 → IsMatrixLinearMemPred92 → MatrixLinearStruct122 → IsPrimeIffPred28 → IsMatrixLinearEqPred1208 → IsPrimeLePred38 → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsCoprimeMemPred6 → MeasurableAbsStruct → IsMatrixLinearEqPred458 → IsCoprimeEqPred → TensorLiouvilleNs176

end PureShimura.MatrixLinearNs2616
