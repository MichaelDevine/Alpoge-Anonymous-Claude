import Proofs.CoreArithmetic.MatrixLinearNs832CoreArithmeticLe
import Proofs.ArtinGalois.CoreArithmeticNs3762AbsStruct20

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1434
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 mvpoly_poly_eq_lem_4 CoreArithmeticNs812 CoreArithmeticNs1252 IsArtinGaloisExistsPred334)

section
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (q : ℕ)
def WittSubspaceNs26 (β : T.G) (w : ValuationSubring T.Ω) : Prop :=
  m.PolynomialRingsNs106 V w ∧ ∃ u, ∀ i, w.valuation (u * T.ι (T.ρ β⁻¹ (m.z i)) - T.ι (m.z i) ^ q) < 1
def MatrixLinearNs2076 (y y' : T.X) : Prop := m.ArtinGaloisNs1088 V y ∧ ∃ u, ∀ i, V.valuation (u * T.ev y' (m.z i) - T.ev y (m.z i) ^ q) < 1
def SchemesCurvesNs450 (Φ : LinearRecurrenceNs94 T) (τ : WittSubspaceNs304 T) : Prop := ∀ i, PolynomialRingsNs1006 V (τ (Φ (m.z i))) ∧ ∀ j, CoreArithmeticNs3798 V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def CoreArithmeticNs3880 {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (N : ℕ) : Prop := (∀ β ∈ 𝓗, ∀ γ ∈ Γ, γ * β ∈ 𝓗 ∧ β * γ ∈ 𝓗) ∧
  ∃ S : Finset G, S.card < N ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def MatrixLinearReductionNs (Y : Set T.X) : Prop := ∀ j, ∀ a : m.A V ⊤, T.PolynomialRingsNs64 j a.1 → (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.coreArithmeticDef_62 V ⊤
def IsCombinatoricsGraphIffPred22 (A : Subgroup T.G) (γ : T.G) (w w' : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.polynomial_rings_exists_lem A, (T.ι f ∈ w ↔ T.ι (T.ρ γ f) ∈ w') ∧ (w.valuation (T.ι f) < 1 ↔ w'.valuation (T.ι (T.ρ γ f)) < 1)
def IsDerivEqZeroPred8 (p : ℕ) (A : Subgroup T.G) (w : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.polynomial_rings_exists_lem A, ∀ N : ℕ, ∃ a ∈ SchemesCurvesNs922 T ⊤ (.range m.z), w.valuation (T.ι f - a) ≤ w.valuation p ^ N
end
def IsValExistsPred18 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ (E : Finset T.G) Y, MatrixLinearReductionNs m V Y → (∀ y ∈ Y, m.ArtinGaloisNs1088 V y ∧ ∀ β ∈ E, MatrixLinearNs2076 m V p y (β • y)) →
  ∃ w, m.PolynomialRingsNs106 V w ∧ (∀ β ∈ E, WittSubspaceNs26 m V p β w) ∧ ∀ f ∈ m.B V ⊥, (∀ y ∈ Y, V.valuation (T.ev y f) = 1) → w.valuation (T.ι f) = 1
def ValStruct10 : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) w π N (f : ℕ) (x : Fin f → Ω), PolynomialRingsLemmasNs K L N → ArtinGaloisNs1148 K w π → CoreArithmeticNs146 K L w x →
  N < 2 * f → ∀ y ∈ L, (w.valuation y < 1 → w.valuation y ≤ w.valuation π)
def IsMatrixLinearExistsPred480 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ w, m.PolynomialRingsNs106 V w → ∃ (j : ℕ) (x : Fin (p ^ T.n) → m.A V ⊤), (∀ i, T.PolynomialRingsNs64 j (x i).1) ∧
  ∀ c : _ → MvPolynomial m.κ (T.IsAbelianHeightsLePred24 V ⊤), ∀ d, (∀ i, (c i).IsHomogeneous d) →
    w.valuation (T.ι (∑ i, MvPolynomial.aeval (fun l => m.z l ^ p) (c i) * (x i).1)) < 1 →
      ∀ i, w.valuation (T.ι (MvPolynomial.aeval (fun l => m.z l ^ p) (c i))) < 1
def IsMvpolyPolyIdealExistsPred42 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ 𝓗, CoreArithmeticNs3880 m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w, WittSubspaceNs26 m V p β w → IsDerivEqZeroPred8 m p (m.Γ ⊓ val_lt_lem_128 β m.Γ) w ∧
  ∀ β' ∈ 𝓗, (WittSubspaceNs26 m V p β' w → β' * β⁻¹ ∈ m.Γ) ∧ ∀ w', WittSubspaceNs26 m V p β' w' →
    ∃ γ ∈ m.Γ, β' * γ * β⁻¹ ∈ m.Γ ∧ IsCombinatoricsGraphIffPred22 (m.Γ ⊓ val_lt_lem_128 β m.Γ) γ w w'
def IsPolynomialRingsEqPred938 : Prop := IsFinrankEqPred26 → cardSumZmodDef → PolynomialRingsNs1888 → CoreArithmeticNs2850 → PolynomialRingsNs1144 → ValStruct10 → IsMatrixLinearExistsPred480 → IsMatrixLinearMemPred18 → IsArtinGaloisExistsPred306 → IsMvpolyPolyIdealExistsPred42
def IsValExistsPred68 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ β w, WittSubspaceNs26 m V p β w → IsDerivEqZeroPred8 m p (m.Γ ⊓ val_lt_lem_128 β m.Γ) w → ∃ s Φ j, ∃ e ∈ m.B V (m.Γ ⊓ val_lt_lem_128 β m.Γ),
  s.1 ∈ AlgebraicNumbers ∧ PolynomialRingsNs1260 s β Φ ∧ T.PolynomialRingsNs64 j e ∧ w.valuation (T.ι e) = 1 ∧ (∀ i, e * Φ (m.z i) ∈ m.B V ⊥) ∧
    ∀ y I τ, IsMvpolyPolyPropPred34 m V y I τ → V.valuation (T.ev y e) = 1 → ArtinGaloisNs2186 m V w (m.Γ ⊓ val_lt_lem_128 β m.Γ) y ∧ m.ArtinGaloisNs1088 V (s • β • y) ∧ SchemesCurvesNs450 m V p Φ τ
def IsPolynomialRingsEqPred880 : Prop := IsFinrankEqPred26 → cardSumZmodDef → IsCompactNormExistsPred → AbsStruct34 → IsMatrixLinearMemPred18 → IsSumIffPred6 → IsValExistsPred68
def IsValExistsPred112 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ 𝓗, CoreArithmeticNs3880 m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w j, ∀ e ∈ m.B V (m.Γ ⊓ val_lt_lem_128 β m.Γ), WittSubspaceNs26 m V p β w →
  T.PolynomialRingsNs64 j e → w.valuation (T.ι e) = 1 → ∃ j', ∃ h : m.A V ⊤, T.PolynomialRingsNs64 j' h.1 ∧ h ∉ m.coreArithmeticDef_62 V ⊤ ∧ ∀ y, m.ArtinGaloisNs1088 V y →
    V.valuation (T.ev y h.1) = 1 → ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) e) = 1 ∧ MatrixLinearNs2076 m V p y ((β * γ) • y) ∧
      ∀ β' ∈ 𝓗, MatrixLinearNs2076 m V p y (β' • y) → β' * (β * γ)⁻¹ ∈ m.Γ
def IsPolynomialRingsEqPred1422 : Prop := IsSumIffPred6 → PolynomialRingsStruct452 → IsValExistsPred18 → IsMvpolyPolyIdealExistsPred42 → IsValExistsPred68 → IsValExistsPred112
def IsPolynomialRingsLePred84 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ η η' β δ s Φ s' Φ' x I τ I' τ' σ Ψ A, β * η = η' * δ → CoreArithmeticNs2718 m V (.zpowers η) →
  CoreArithmeticNs2718 m V (.zpowers η') → PolynomialRingsNs1260 s δ Φ → s • δ • x = x → IsMvpolyPolyPropPred34 m V x I τ → m.WittSubspaceNs42 AlgebraicNumbers x → IsCoeffExistsPred14 V p σ → CombinatoricsGraphNs800 m σ Ψ A x → A ∈ T.Op →
  A ≤ m.Γ ⊓ val_lt_lem_128 η m.Γ → (∀ i, Ψ (T.ρ η⁻¹ (m.z i)) = T.ρ η'⁻¹ (m.z i)) → MatrixLinearNs2076 m V p (η • x) (η' • x) ∧ (PolynomialRingsNs1260 s' β Φ' →
    IsMvpolyPolyPropPred34 m V (η • x) I' τ' → m.ArtinGaloisNs1088 V (s' • β • η • x) → SchemesCurvesNs450 m V p Φ' τ' → PolynomialRingsNs1660 m V Φ' ⊥ (η • x) → SchemesCurvesNs450 m V p Φ τ ∧ PolynomialRingsNs1660 m V Φ ⊥ x)
def IsPolynomialRingsEqPred120 : Prop := IsFinrankEqPred26 → IsMatrixLinearEqPred912 → AbsStruct34 → IsCoeffLePred20 → IsSumIffPred6 → IsPolynomialRingsLePred84
def IsValExistsPred14 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ s g Φ x I τ w, PolynomialRingsNs1260 s g Φ → IsMvpolyPolyPropPred34 m V x I τ → m.ArtinGaloisNs1088 V (s • g • x) → SchemesCurvesNs450 m V p Φ τ → ConvexMeasureNs1494 m V τ w →
  WittSubspaceNs26 m V p g w ∧ (CoreArithmeticNs3758 m V p s g Φ x I τ → PolynomialRingsNs1660 m V Φ ⊥ x → IsDerivEqZeroPred8 m p (m.Γ ⊓ val_lt_lem_128 g m.Γ) w → ∃ j, ∃ h ∈ m.A V ⊤, T.PolynomialRingsNs64 j h ∧
    V.valuation (T.ev x h) = 1 ∧ ∀ y, V.valuation (T.ev y h) = 1 → ArtinGaloisNs2186 m V w (m.Γ ⊓ val_lt_lem_128 g m.Γ) y →
      m.ArtinGaloisNs1088 V (s • g • y) ∧ PolynomialRingsNs1660 m V Φ (m.Γ ⊓ val_lt_lem_128 g m.Γ) y)
def IsPolynomialRingsEqPred1102 : Prop := IsFinrankEqPred26 → cardSumZmodDef → AbsStruct34 → IsArtinGaloisExistsPred306 → IsCoeffLePred20 → IsCoeffNeZeroPred10 → IsSumIffPred6 → IsValExistsPred14

def submoduleMatrixDef (D : PolynomialRingsNs280) (p M : ℕ) (δ : CoreArithmeticNs1920 D.n ℚ) : Set (CoreArithmeticNs1920 D.n ℚ) :=
  {β | ArtinGaloisNs3002 D D p β ∧ Eqv p M β 1 ∧ ∃ d η η', d.Coprime p ∧ ArtinGaloisNs3002 D D d η ∧ ArtinGaloisNs3002 D D d η' ∧ β * η = η' * δ}
def IsCardExistsPred16 : Prop := ∀ D c 𝔱 M, ContainsSpecialLinear D c 𝔱 → 0 < M → 3 ∣ M → ComplexAnalyticNs6 fun p v => ∀ δ, SchemesCurvesNs588 v c 𝔱 δ → δ ∈ submoduleMatrixDef D p M δ ∧
  ∃ S : Finset (CoreArithmeticNs1920 D.n ℚ), S.card < 2 * p ^ matrixLinearDef_510 D.L D.y₀ ∧ ∀ β ∈ submoduleMatrixDef D p M δ, ∃ t ∈ S, t ∈ submoduleMatrixDef D p M δ ∧ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, β = t * matrixMatrixDef_106 γ.1
def IsPrimeValExistsPred12 : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ, IsCoeffExistsPred14 V p σ
def IsLinearRecurrenceNePred : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), PolynomialRingsNs402 fun _ v => ∀ d α y, ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred334 v C y → IsArtinGaloisExistsPred334 v C (mvpoly_poly_eq_lem_4 α y)
variable {p : ℕ} (v : CoreArithmeticNs226 p) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644)
def IsValLtPred4 (y y' : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ i, CoreArithmeticNs812 v C i y ∧ CoreArithmeticNs812 v C i y' ∧
  ∀ j, v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1
structure IsPolynomialRingsNeZeroPred18 (δ : T.G) : Prop where
  one : ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ (∃ y, CoreArithmeticNs1252 v C h y) ∧ ∀ y, CoreArithmeticNs1252 v C h y → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
    IsValLtPred4 v C y (mvpoly_poly_eq_lem_4 (o.mat δ * matrixMatrixDef_106 γ.1) y) ∧ ∀ β ∈ submoduleMatrixDef D p 3 (o.mat δ), IsValLtPred4 v C y (mvpoly_poly_eq_lem_4 β y) → ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = matrixMatrixDef_106 γ'.1 * (o.mat δ * matrixMatrixDef_106 γ.1)
  artin_galois_exists_of_submodule_lem : CoreArithmeticNs3762.Stab v C 1 {β | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = matrixMatrixDef_106 γ'.1 * (o.mat δ * matrixMatrixDef_106 γ.1)}
  core_arithmetic_eq_lem_25010 : ∀ s Φ y I τ, PolynomialRingsNs1260 s δ Φ → IsMvpolyPolyPropPred34 m v.V y I τ → (∃ u : PolynomialRingsNs8 T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.ArtinGaloisNs1088 v.V (t • δ • y) ∧
    ∀ i, CoreArithmeticNs3798 v.V (u * τ (Φ (m.z i)) - τ (m.z i) ^ p)) → CoreArithmeticNs3762.MatrixLinearNs718 v C (o.mat δ) (o.pr y)
def TensorLiouvilleNs176 : Prop := IsMatrixLinearEqPred320 fun _ C c 𝔱 M _ o m => M = 3 → ComplexAnalyticNs6 fun _ v => ∀ δ, SchemesCurvesNs588 v c 𝔱 (o.mat δ) → IsPolynomialRingsNeZeroPred18 v C o m δ
def IsPolynomialRingsEqPred494 : Prop := MatrixLinearNs806.MatrixLinearNs14 → IsZetaLseriesExistsPred2 → IsFinrankEqPred26 → AbsStruct34 → IsArtinGaloisExistsPred192 → IsSumIffPred6 → IsValExistsPred18 → IsMvpolyPolyIdealExistsPred42 → IsValExistsPred68 → IsValExistsPred112 → IsPolynomialRingsLePred84 → IsValExistsPred14 → IsCardExistsPred16 → IsPrimeValExistsPred12 → IsLinearRecurrenceNePred → IsArtinGaloisEqPred1248 → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 →
  CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsCoprimeIffPred → IsCoprimeMemPred6 → IsPrimeLePred38
def IsPolynomialRingsEqPred540 : Prop := MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.IsMatrixLinearLtPred → IsZetaLseriesExistsPred2 → IsMatrixLinearEqPred1402 → IsFinrankEqPred26 → cardSumZmodDef → IsMatrixLinearEqPred912 → AbsStruct34 → MvpolyPolyMatrixStruct36 → IsArtinGaloisExistsPred192 → IsIdealExistsPred8 → IsSumIffPred6 → IsMatrixLinearMemPred18 → IsArtinGaloisIffPred80 → IsMvpolyPolyIdealExistsPred42 → IsValExistsPred112 → IsValExistsPred14 → IsCardExistsPred16 →
  IsPrimeLePred38 → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsCoprimeIffPred → MeasurableAbsStruct → IsMatrixLinearEqPred458 → IsCoprimeEqPred → TensorLiouvilleNs176

end PureShimura.PolynomialRingsNs1434
