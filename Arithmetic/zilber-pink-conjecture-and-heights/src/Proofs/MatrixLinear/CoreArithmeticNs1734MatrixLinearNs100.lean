import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisNe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 MvPolynomial

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) {M : ℕ} (N : ℕ) (a a' : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s M)
  (κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) {A : Type} [CommRing A] (j : e.W →+* A)
abbrev MatrixLinearNs100 := MvPolynomial (a.R ⊕ a'.R ⊕ Fin e.s.N × Fin e.s.N) e.W
def val (x : a.R →+* A) (x' : a'.R →+* A) (Γ : CoreArithmeticNs1920 e.s.N A) (f : MatrixLinearNs100 e a a') : A :=
  eval₂ j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2)) f
def CoreArithmeticNs1322 (α : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V) (Γ : CoreArithmeticNs1920 e.s.N e.w.V) : Prop :=
  CoreArithmeticNs3762.ArtinGaloisNs3002 D D (p ^ (2 * N)) α ∧ IsNormLePred52 M (matrix_linear_prop_lem_860 p α) κ ∧ ∃ E E', a.ArtinGaloisNs2186 x y E ∧ a'.ArtinGaloisNs2186 x' (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y) E' ∧
    (p : ℂ) ^ (2 * N) • (E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α) = Γ.map e.w.V.subtype * E
def MatrixLinearNs4 (x : a.R →+* A) (x' : a'.R →+* A) (Γ : CoreArithmeticNs1920 e.s.N A) : Prop :=
  ∀ f, (∀ α y ξ val_fld_48 Γ', CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ' → val e a a' e.ι ξ val_fld_48 Γ' f = 0) → val e a a' j x x' Γ f = 0
def AbsVariant (α : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ d β β' τ h, Nat.Coprime d p ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D d β ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D d β' ∧
  y = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β D.y₀ ∧ CoreArithmeticNs3762.WittSubspaceNs24 e.w e.𝔱 3 h τ ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D (p ^ N) τ ∧ h ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 e.𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ∧
  (∀ x, (∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) ∧ α * β = β' * (τ * e.δ ^ N)
def ArtinGaloisNs2456 (x : a.R →+* A) (x' : a'.R →+* A) (Γ : CoreArithmeticNs1920 e.s.N A) : Prop := ∀ (i : ℕ) f, (∀ α y ξ val_fld_48 Γ', AbsVariant e N α y →
  CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ' → (p : e.w.V) ^ i ∣ val e a a' e.ι ξ val_fld_48 Γ' f) → (p : A) ^ i ∣ val e a a' j x x' Γ f
def ConvexMeasureDynNs (φ : A →+* A) : Prop := MatrixLinearNs1720 p A ∧ Lift p φ ∧ φ.comp j = j.comp e.artinGaloisDef_1360 ∧ (Ideal.span {(p : A)}).IsMaximal
def CoreArithmeticInjNs2 (x : a.R →+* A) : Prop := ∃ ξ y E, a.ArtinGaloisNs2186 ξ y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w, e.ι w = ξ c ∧ x c = j w
def MatrixLinearNs1196 (φ : A →+* A) (x : a.R →+* A) (G : CoreArithmeticNs1920 e.s.N A) : Prop := ∃ φ₀, CoreArithmeticNs3762.Lift a φ₀ ∧ CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 a φ₀) φ x G
def IsAbsPropPred12 {n : ℕ} (φ : A →+* A) (G : CoreArithmeticNs1920 n A) : ℕ → CoreArithmeticNs1920 n A
  | 0 => 1
  | N + 1 => (IsAbsPropPred12 φ G N).map φ * G
def MatrixLinearNs974 (Γ₀ : CoreArithmeticNs1920 e.s.N A) : Prop := ∀ (F : Type) [Field F] [CharZero F] (f : A →+* F),
  ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring F), Γ₀.map f = (p : F) ^ N • g
def MatrixLinearNs1276 {k : Type} [Field k] (ρ : A →+* LaurentSeries k) {R : Type} [CommRing R] (x : R →+* A) : Prop :=
  ∀ f, ρ (x f) ∈ (algebraMap (PowerSeries k) (LaurentSeries k)).range
def IsWittSubspacePropPred38 (Q : ∀ {M : ℕ} (_ : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s M) (O : Type) [CommRing O], (e.W →+* O) → (O →+* O) → Prop) : Prop :=
  ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ (O : Type) [CommRing O] j φ, ConvexMeasureDynNs e j φ → Q a O j φ
structure IsInjAbsLePred4 : Prop where
  PolynomialRingsStruct354 : IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k) N x G G' Γ₀,
    Function.Surjective ρ → ρ p = 0 → CoreArithmeticInjNs2 e a j x → MatrixLinearNs1276 ρ x → MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) →
    coreArithmeticDef_382 p e.H e.μ ⊤ G' → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G') → MatrixLinearNs974 e N Γ₀ → ConvexMeasureCellNs6 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ matrix_linear_exists_lem_1216 D p 3, ∃ x' g G₂, MatrixLinearNs1276 ρ x' ∧ Lie.MatrixLinearNs34 e.H.L g ∧
      ArtinGaloisNs2456 e N a a' κ j x x' (g * (Γ₀.map (φ ^ N : O →+* O) * IsAbsPropPred12 φ G N)) ∧ MatrixLinearNs1196 e a' φ x' G₂ ∧
      ConvexMeasureCellNs6 φ (G'.map (φ ^ N : O →+* O)) G₂ g
  threeSiteGhzOrWittVar : IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ κ₂ ∈ matrix_linear_exists_lem_1216 D p 3,
    ∀ x₁ x₂ Γ (g : CoreArithmeticNs1920 e.s.N O), MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → IsUnit g → ArtinGaloisNs2456 e N a a₁ κ₁ j x x₁ Γ →
      ArtinGaloisNs2456 e N a a₂ κ₂ j x x₂ (g * Γ) → ArtinGaloisNs2456 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
  polynomial_rings_prop_lem_878 : IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → MatrixLinearNs1196 e a φ' x G → MatrixLinearNs1196 e a' φ' x' G' → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) →
    ConvexMeasureCellNs6 φ' G G' Γ → CoreArithmeticNs3732 e.H e.μ Γ → ArtinGaloisNs2456 e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → ArtinGaloisNs2456 e N a a' κ (PowerSeries.C.comp j) x x' Γ
  alg : IsWittSubspacePropPred38 e fun {M} a O _ j _ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ x x' Γ, MatrixLinearNs4 e N a a' κ j x x' Γ →
    (∀ i, IsAlgebraic ↥(x.range ⊔ j.range) (x' (a'.t i))) ∧ ∀ i i', IsAlgebraic ↥(x.range ⊔ j.range) (Γ i i')
  tac_step_34 : ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M), ∀ N κ ξ val_fld_48 Γ, MatrixLinearNs4 e N a a' κ e.ι ξ val_fld_48 Γ →
    ∃ α y, CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ
def IsSubmoduleAbsExistsPred60 : Prop := IsPrimePrimeExistsPred fun e _ => IsInjAbsLePred4 e

end PureShimura.CoreArithmeticNs1734
