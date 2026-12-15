import Proofs.PolynomialRings.ArtinGaloisNs880LinearRecurrenceNs94
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2324
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880
open Matrix MvPolynomial
open PolynomialRingsNs1684 (ArtinGaloisNs2550)

def SchemesCurvesStruct138 (Q : ∀ {p : ℕ} [Fact p.Prime], CoreArithmeticNs3786 p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : CoreArithmeticNs3786 p), Q u
def IsPrimeEqPred80 {O : Subring ℂ} (s : O →+* ℂ) : Prop := ∀ a : O, IsAlgebraic ℚ a.1 → s a = a
variable {p : ℕ} [Fact p.Prime]
def PolynomialRingsNs922 (u : CoreArithmeticNs3786 p) (w : CoreArithmeticNs3762.CoreArithmeticNs226 p) : Prop := ∀ x, x ∈ w.V ↔ u.v.ν x ≤ 1
def MatrixLinearNs62 (u u' : CoreArithmeticNs3786 p) (τ : LinearRecurrenceNs94) : Prop := (∀ a, u'.v.ν (τ a) = u.v.ν a) ∧ ∀ a, τ a ∈ u'.K ↔ a ∈ u.K
def IsMatrixLinearEqPred2020 : Prop := (∀ (p : ℕ) [Fact p.Prime] (e : CoreArithmeticNs1734.Loc p), ∃ u : CoreArithmeticNs3786 p, u.v = e.v ∧ u.K = e.K) ∧
  (SchemesCurvesStruct138 fun {p _} u => (∀ τ : LinearRecurrenceNs94, ∃ u', MatrixLinearNs62 u' u τ) ∧ ∃ w, PolynomialRingsNs922 u w ∧ IsAdicComplete (Ideal.span {(p : w.V)}) w.V) ∧
  (∀ s : ℂ →+* ℂ, ∃ τ : LinearRecurrenceNs94, ∀ a, IsAlgebraic ℚ a → τ a = s a) ∧ ∀ V : ValuationSubring ℂ, (∀ q : ℚ, (q : ℂ) ∈ V) →
    ∃ s : V.toSubring →+* ℂ, IsPrimeEqPred80 s ∧ ∀ a, s a = 0 ↔ V.valuation a.1 < 1
def IsSchemesCurvesIffPred18 : Prop := SchemesCurvesStruct138 fun u => ∃ (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (V : ValuationSubring ℂ) (l : O ≤ V.toSubring)
  (s : V.toSubring →+* ℂ), ArtinGaloisNs2220 u e O ∧ IsPrimeEqPred80 s ∧ (∀ f (a : V.toSubring), a.1 = e f → s a = (PowerSeries.constantCoeff f : u.W).1) ∧
    ∀ a, a ∈ V ↔ ∃ b c : O, s (Subring.inclusion l c) ≠ 0 ∧ a * c = b
def IsMvpolyPolyIffPred8 : Prop := SchemesCurvesStruct138 fun {p _} u => ∀ e (u' u'' : CoreArithmeticNs3786 p) s' s'' (κ : Type) [Fintype κ] (a b : κ → ℂ), PolynomialRingsNs234 u e u' s' → PolynomialRingsNs234 u e u'' s'' →
  (∀ i, u'.v.ν (a i) ≤ 1 ∧ u''.v.ν (b i) ≤ 1) → (∀ h : MvPolynomial κ ℤ, u'.v.ν (aeval a h) < 1 ↔ u''.v.ν (aeval b h) < 1) →
  ∃ τ, MatrixLinearNs62 u' u'' τ ∧ ∀ i, u''.v.ν (τ (a i) - b i) < 1
def IsMvpolyPolyIdealExistsPred36 : Prop := SchemesCurvesStruct138 fun {p _} u => ∀ w, PolynomialRingsNs922 u w → ∀ m (R : Type) [CommRing R] (t : Fin m → R), CoreArithmeticNs1734.MatrixLinearNs1720 p R →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (X i) = Ideal.Quotient.mk _ (t i)) →
  (∀ x : R →+* IsLocalRing.ResidueField w.V, ∃ x' : R →+* w.V, (∀ f, (x' f).1 ∈ u.K) ∧ (IsLocalRing.residue w.V).comp x' = x) ∧
  ∀ x : R →+* u.W, ∃ F : R →+* PowerSeries u.W, PowerSeries.constantCoeff.comp F = x ∧
    ∀ f, (p : PowerSeries u.W) ∣ F f → (p : R) ∣ f

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
def IsCoreArithmeticIffPred42 (D : PolynomialRingsNs280) {F : Type} [Field F] [CharZero F] (g : CoreArithmeticNs1920 D.n F) : Prop := ∀ Q, MatrixLinearNs92 D Q → ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (f : F →+* A) (x : IsPolynomialRingsEqPred490 D.n A), aeval (g.map f *ᵥ x) Q = aeval x Q
def WittSubspaceNs42 (F : Subfield ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ C.ζ 3 ∈ F ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ F
def IsWittSubspacePropPred20 (Q : ∀ {D : PolynomialRingsNs280}, D.LinearRecurrenceNs6 → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (p : ℕ) [Fact p.Prime], Q C p
def IsPolynomialRingsEqPred18 : Prop := IsWittSubspacePropPred20 fun {D} C p _ => (∀ σ y y' w, C.SchemesCurvesNs244 σ y y' w → ∃! a : CoreArithmeticNs1920 D.n ℤ_[p], MatrixLinearNs2044 C σ y y' a) ∧
  (∀ σ y y' (a : CoreArithmeticNs1920 D.n ℤ_[p]), MatrixLinearNs2044 C σ y y' a → Lie.MatrixLinearNs34 D.L a) ∧ ∀ F y, WittSubspaceNs42 C F y → ∃ ρ : LinearRecurrenceNs94 → CoreArithmeticNs1920 D.n ℤ_[p],
    (∀ σ, (∀ z ∈ F, σ z = z) → MatrixLinearNs2044 C σ y y (ρ σ)) ∧ CoreArithmeticNs3162 {σ | ∀ z ∈ F, σ z = z} (fun b => ∀ a ∈ b, IsAlgebraic F a) ρ
def IsLinearRecurrenceMemPred14 : Prop := IsWittSubspacePropPred20 fun {D} C p _ => (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsCoreArithmeticIffPred42 D (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1)) ∧ ∀ 𝔱 c, D.ConvexMeasureNs1540 𝔱 c →
  (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) → (∀ δ, D.MatrixLinearNs62 D δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → IsCoreArithmeticIffPred42 D δ) ∧
    ∀ σ w y y' (a : CoreArithmeticNs1920 D.n ℤ_[p]), C.SchemesCurvesNs244 σ c c w → MatrixLinearNs2044 C σ y y' a → IsCoreArithmeticIffPred42 D (matrix_linear_prop_lem_28 a)
def IsSubmoduleProdEventuallyPred2 : Prop := IsWittSubspacePropPred20 fun {D} C p _ => ∀ (V : ValuationSubring ℂ) (s : V.toSubring →+* ℂ) y y' i (r : Fin (C.r 3) → V.toSubring),
  IsPrimeEqPred80 s → (∀ q : ℚ, (q : ℂ) ∈ V) → y ∈ D.X → y' ∈ D.X → (∀ j, C.θ 3 y j = r j * C.θ 3 y i ∧ C.θ 3 y' j = s (r j) * C.θ 3 y' i) →
  ∃ g : CoreArithmeticNs1920 D.n ℤ_[p], (∀ j, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])) ∧ ∀ (σ σ' : LinearRecurrenceNs94) a a',
    (∀ z, σ z ∈ V ↔ z ∈ V) → (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → MatrixLinearNs2044 C σ y y a → MatrixLinearNs2044 C σ' y' y' a' → a' * g = g * a
def IsNormExistsPred6 : Prop := IsWittSubspacePropPred20 fun {D} C p _ => ∀ (v : ArtinGaloisNs2550 p) y i (η : ℝ), y ∈ D.X → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' ∈ D.X,
  (∀ j, v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ (σ : LinearRecurrenceNs94) (a a' : CoreArithmeticNs1920 D.n ℤ_[p]),
    (∀ z, v.ν (σ z) = v.ν z) → MatrixLinearNs2044 C σ y y a → MatrixLinearNs2044 C σ (arithmeticAction γ y') (arithmeticAction γ y') a' → ∀ k k', ‖(a' - a) k k'‖ < η
variable (S : CoreArithmeticNs3786 p → (LinearRecurrenceNs94 → CoreArithmeticNs1920 D.n ℤ_[p]) → CoreArithmeticNs1920 D.n ℂ)
def Val (u : CoreArithmeticNs3786 p) (y : IsPolynomialRingsEqPred490 D.n ℝ) (θ : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := WittSubspaceNs42 C u.K y ∧ ∃ ρ, (∀ σ ∈ u.G ∅, MatrixLinearNs2044 C σ y y (ρ σ)) ∧ u.CoreArithmeticNs42 ∅ ρ ∧
  S u ρ = ad D.L ℂ θ
def IsArtinGaloisExistsPred218 : Prop := IsWittSubspacePropPred20 fun {D} C p _ => ∀ S, MatrixLinearNs1454 S → (∀ (u : CoreArithmeticNs3786 p) y, WittSubspaceNs42 C u.K y → ∃! θ, Val C S u y θ) ∧ ∀ Q, MatrixLinearNs92 D Q →
  (∀ (u u' : CoreArithmeticNs3786 p) τ y y' θ θ' (a : CoreArithmeticNs1920 D.n ℤ_[p]), MatrixLinearNs62 u u' τ → MatrixLinearNs2044 C τ y y' a → IsCoreArithmeticIffPred42 D (matrix_linear_prop_lem_28 a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)) ∧
  (∀ (u : CoreArithmeticNs3786 p) j α y θ θ', CoreArithmeticNs3762.ArtinGaloisNs3002 D D (p ^ j) α → IsCoreArithmeticIffPred42 D α → Val C S u y θ → Val C S u (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y) θ' → aeval θ' Q = aeval θ Q) ∧
  ∀ (u : CoreArithmeticNs3786 p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
def IsSchemesCurvesEqPred354 : Prop := IsZetaLseriesExistsPred2 → MatrixLinearNs806.MatrixLinearNs14 → IsPolynomialRingsEqPred18 → IsLinearRecurrenceMemPred14 → IsNormExistsPred6 → IsArtinGaloisExistsPred218

variable {C} in
def Sub (u : CoreArithmeticNs3786 p) (g : CoreArithmeticNs1734.CoreArithmeticNs3436 D C) : Prop := (∀ a ∈ g.K₁, a ∈ u.j.range) ∧ ∀ i j, g.P₀ i j ∈ u.j.range
def IsPrimePropPred32 (Q : ∀ {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {p : ℕ} [Fact p.Prime] (_ : CoreArithmeticNs3786 p) (w : CoreArithmeticNs3762.CoreArithmeticNs226 p) {s : CoreArithmeticNs3762.WittSubspaceNs8}
    (_ : ∀ M, Set (CoreArithmeticNs3762.ComplexAnalyticNs64 w C s M)) (_ : ∀ {M} (a : CoreArithmeticNs3762.ComplexAnalyticNs64 w C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R), Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (g : CoreArithmeticNs1734.CoreArithmeticNs3436 D C), ∃ c, ∀ (p : ℕ) [Fact p.Prime] (u : CoreArithmeticNs3786 p) w δ 𝒜 Φ, c < p → PolynomialRingsNs922 u w → Sub u g →
    CoreArithmeticNs3762.CoprimeValStruct w C g.r 3 D.y₀ g.𝔱 δ → CoreArithmeticNs3762.ArtinGaloisStruct562 w C g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ → Q C u w 𝒜 Φ
def IsMvpolyPolyEqPred8 (w : CoreArithmeticNs3762.CoreArithmeticNs226 p) (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := CoreArithmeticNs3762.CoreArithmeticNs1252 w C (h.map (Int.castRingHom _)) y
def CardStruct106 : Prop := IsPrimePropPred32 fun C p _ _ w _ 𝒜 _ => ∀ a ∈ 𝒜 3, ∀ i f, CoreArithmeticNs3762.SchemesCurvesNs6 a i f → ∀ k h, h.IsHomogeneous k →
  ((p : a.R) ∣ aeval f h ↔ ¬ ∃ y, IsMvpolyPolyEqPred8 C w h y)
def IsSchemesCurvesExistsPred38 : Prop := IsPrimePropPred32 fun {D} _ _ _ _ _ _ 𝒜 Φ => ∃ a ∈ 𝒜 3, ∃ φ x E, CoreArithmeticNs3762.Lift a φ ∧ CoreArithmeticNs3762.CoreArithmeticNs3732 (Φ a φ) ∧ a.ArtinGaloisNs2186 x D.y₀ E
def CoreArithmeticNs3620 (w : CoreArithmeticNs3762.CoreArithmeticNs226 p) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := CoreArithmeticNs3762.IsArtinGaloisExistsPred334 w C y ∧ ∀ k h, h.IsHomogeneous k → (∃ y', IsMvpolyPolyEqPred8 C w h y') → IsMvpolyPolyEqPred8 C w h y
def IsAbelianHeightsEqPred958 : Prop := IsPrimePropPred32 fun {D} C _ _ u w _ _ _ => ∀ S, MatrixLinearNs1454 S → ∀ Q y y' θ θ', MatrixLinearNs92 D Q → CoreArithmeticNs3620 C w y → CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint w C 3 0 y y' →
  Val C S u y θ → Val C S u y' θ' → aeval θ' Q = aeval θ Q ∧ aeval θ Q ∈ u.j.range
def IsSchemesCurvesEqPred212 : Prop := MatrixLinearNs806.MatrixLinearNs14 → IsMvpolyPolyPrimeLtPred2 → IsMvpolyPolyIdealExistsPred36 → IsPolynomialRingsEqPred18 → IsLinearRecurrenceMemPred14 → IsArtinGaloisExistsPred218 → CardStruct106 → IsSchemesCurvesExistsPred38 → IsAbelianHeightsEqPred958
def IsFinrankExistsPred180 : Prop := CoreArithmeticNs1734.IsPrimePrimeExistsPred fun {D C p _} e _ => ∃ ε : ℤˣ, ∀ (u : CoreArithmeticNs3786 p), u.v = e.v → u.K = e.K → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : CoreArithmeticNs1920 D.n ℤ_[p]),
  IsPolynomialRingsEqPred1472 σ z → MatrixLinearNs2044 C σ D.y₀ D.y₀ a → (matrix_linear_prop_lem_28 a).map u.j =
    1 + (u.j z.1.1 ^ ε.1 - 1) • D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀
def IsPrimeExistsPred120 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ (g : CoreArithmeticNs1734.CoreArithmeticNs3436 D (S.C D)) (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime], c < p →
  (∀ v : ArtinGaloisNs2550 p, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → v.σ ζ = ζ → ∃ e : CoreArithmeticNs1734.ConvexMeasureNs1330 D (S.C D) p, e.v = v ∧ e.toCoreArithmeticNs3436 = g) ∧ ∀ (u : CoreArithmeticNs3786 p) w, PolynomialRingsNs922 u w → ζ ∈ u.j.range →
    Sub u g ∧ ∃ δ 𝒜 Φ, CoreArithmeticNs3762.CoprimeValStruct w (S.C D) g.r 3 D.y₀ g.𝔱 δ ∧ CoreArithmeticNs3762.ArtinGaloisStruct562 w (S.C D) g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ
def IsNcardExistsPred28 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (u : CoreArithmeticNs3786 p) w IsMatrixExistsPred86 Q y y' θ θ',
  c < p → ArtinGaloisNs1064.LinearRecurrenceNatNs8 u.v → ζ ∈ u.j.range → PolynomialRingsNs922 u w → MatrixLinearNs1454 IsMatrixExistsPred86 → MatrixLinearNs92 D Q → CoreArithmeticNs3762.IsArtinGaloisExistsPred334 w (S.C D) y → CoreArithmeticNs3762.IsArtinGaloisExistsPred334 w (S.C D) y' →
    Val (S.C D) IsMatrixExistsPred86 u y θ → Val (S.C D) IsMatrixExistsPred86 u y' θ' → aeval θ' Q = aeval θ Q
def IsComplexAnalyticEqPred76 : Prop := MatrixLinearNs806.MatrixLinearNs14 → IsMvpolyPolyPrimeLtPred2 → IsMatrixLinearEqPred2020 → IsSchemesCurvesIffPred18 → IsMvpolyPolyIffPred8 → IsMvpolyPolyIdealExistsPred36 → IsPolynomialRingsEqPred18 → IsLinearRecurrenceMemPred14 → IsSubmoduleProdEventuallyPred2 → IsArtinGaloisExistsPred218 → CardStruct106 → IsAbelianHeightsEqPred958 → ∀ S, IsPrimeExistsPred120 S → IsNcardExistsPred28 S
def IsSchemesCurvesEqPred282 : Prop := TensorLiouvilleNs180.IsLinearRecurrenceExistsPred54 → TensorLiouvilleNs180.IsAbelianHeightsLtPred4 → IsPrimeExistsPred76 → IsMatrixLinearEqPred2020 → IsPolynomialRingsEqPred18 → IsArtinGaloisExistsPred218 → IsFinrankExistsPred180 → ∀ S, IsPrimeExistsPred120 S → IsNcardExistsPred28 S → IsMvpolyPolySumEqPred2 S

end PureShimura.ArtinGaloisNs880
