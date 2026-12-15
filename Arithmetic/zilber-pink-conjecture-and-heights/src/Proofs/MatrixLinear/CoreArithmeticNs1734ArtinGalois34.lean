import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixLinearNs956

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280

def artinGaloisDef_34 {n : ℕ} (F : Type) [Field F] [CharZero F] (a : IsPolynomialRingsEqPred490 n ℚ) : IsPolynomialRingsEqPred490 n F := fun i => (a i : F)
def convexMeasureDef_686 {n : ℕ} (F : Type) [Field F] [CharZero F] (U : MatrixLinearNs1520 n) : Submodule F (IsPolynomialRingsEqPred490 n F) :=
  Submodule.span F ((fun x i => (x i : F)) '' (U : Set (IsPolynomialRingsEqPred490 n ℚ)))
def IsMatrixLinearIffPred126 : Prop := ∀ (D : PolynomialRingsNs280), ∀ y ∈ D.X, ∀ d δ (F : Type) [Field F] [CharZero F], CoreArithmeticNs3762.ArtinGaloisNs3002 D D d δ → CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ y = y →
  MatrixLinearNs956 D.L (δ.map (Rat.cast : ℚ → F)) → (∀ m : ℕ, 0 < m → ∀ a b, δ ^ m *ᵥ a = a → δ ^ m *ᵥ b = b → ad D.L ℚ a *ᵥ b = 0) →
  ∃ 𝔱, LinearRecurrenceNs158 D 𝔱 y ∧ ∀ m : ℕ, 0 < m → (∀ a, δ ^ m *ᵥ a = a ↔ a ∈ 𝔱) ∧ ∀ x, ∃ a ∈ 𝔱, ∃ z, x = a + (δ ^ m - 1) *ᵥ z
def IsMatrixLinearNeZeroPred14 : Prop := ∀ n l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l), MatrixLinearNs1452.Std H → ∀ (F : Type) [Field F] [CharZero F], ∀ t ∈ MatrixLinearNs1452.T H (⊤ : Subring F),
  (∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → t i i ^ m ≠ 1) → ∀ g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring F), g * t = t * g → g ∈ MatrixLinearNs1452.T H ⊤
def IsSchemesCurvesExistsPred72 : Prop := ∀ (D : PolynomialRingsNs280) 𝔱 x, LinearRecurrenceNs158 D 𝔱 x → ∃ t ∈ 𝔱, ∀ (F : Type) [Field F] [CharZero F] (g : CoreArithmeticNs1920 D.n F), Lie.MatrixLinearNs34 D.L g →
  (∀ a ∈ 𝔱, g *ᵥ artinGaloisDef_34 F a = artinGaloisDef_34 F a) → g ∈ Algebra.adjoin F {ad D.L F (artinGaloisDef_34 F t)}
def IsMatrixLinearExistsPred564 : Prop := ∀ (D : PolynomialRingsNs280) U y 𝔱 x ρ, D.ConvexMeasureNs1540 U y → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → LinearRecurrenceNs158 D 𝔱 x → LinearRecurrenceNs20 D 𝔱 ρ →
  (∀ m : ℕ, 0 < m → ∀ a, ρ ^ m *ᵥ a = a → a ∈ 𝔱) → ∀ (F : Type) [Field F] [CharZero F] (a g : CoreArithmeticNs1920 D.n F), Lie.MatrixLinearNs34 D.L a →
  ρ.map Rat.cast * a = a * g → (∀ z ∈ U, g *ᵥ artinGaloisDef_34 F z ∈ convexMeasureDef_686 F U) → ∀ z ∈ 𝔱, a⁻¹ *ᵥ artinGaloisDef_34 F z ∈ convexMeasureDef_686 F U
def IsMatrixLinearEqZeroPred48 : Prop := ∀ (D : PolynomialRingsNs280) (F : Type) [Field F] [CharZero F] (g A : CoreArithmeticNs1920 D.n F) (h : IsPolynomialRingsEqPred490 D.n F), MatrixLinearNs956 D.L g → CoreArithmeticNs3092 (ad D.L F h) →
  (∀ b b', ad D.L F h *ᵥ b = 0 → ad D.L F h *ᵥ b' = 0 → ad D.L F b *ᵥ b' = 0) → ad D.L F h * A = 0 →
  (∀ v, (g - 1) ^ D.n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) → ∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L F a *ᵥ b = 0
def IsPrimeNormIffPred : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] (g : CoreArithmeticNs1920 D.n ℚ_[l]), 2 < l → Lie.MatrixLinearNs34 D.L g →
  (∀ i j, ‖(g - 1) i j‖ ≤ ‖(l : ℚ_[l])‖ ∧ ‖g⁻¹ i j‖ ≤ 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[l] {g} ∧
    ∀ z, ad D.L _ a *ᵥ z = 0 ↔ g *ᵥ z = z
def IsMatrixLinearEqPred856 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y u U, C.SchemesCurvesNs244 σ y y u → D.ConvexMeasureNs1540 U y → CombinatoricsGraphNs26 u U U

end PureShimura.CoreArithmeticNs1734
