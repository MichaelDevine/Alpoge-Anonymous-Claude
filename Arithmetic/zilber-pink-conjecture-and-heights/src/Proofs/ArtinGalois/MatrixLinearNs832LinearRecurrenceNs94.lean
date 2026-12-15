import Proofs.MatrixLinear.SchemesCurvesNsPrime258

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open scoped Classical

variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ)
abbrev LinearRecurrenceNs94 (T : CombinatoricsGraphNs618) := T.R ≃ₐ[AlgebraicNumbers] T.R
abbrev WittSubspaceNs304 (T : CombinatoricsGraphNs618) := T.R →ₐ[AlgebraicNumbers] PolynomialRingsNs8 T ℂ
def ConvexMeasureSitesNs (A : Subgroup T.G) : Prop := A ∈ T.Op ∧ A ≤ m.Γ ∧ (A.subgroupOf m.Γ).Normal
abbrev val_lt_lem_128 (g : T.G) (A : Subgroup T.G) : Subgroup T.G := A.comap (MulAut.conj g).toMonoidHom
structure CoreArithmeticNs3758 (q : ℕ) (s : ℂˣ) (g : T.G) (Φ : LinearRecurrenceNs94 T) (x : T.X) (I : MatrixLinearNs1568 m) (τ : WittSubspaceNs304 T) : Prop where
  matrix_linear_eq_lem_3254 : IsMvpolyPolyPropPred34 m V x I τ ∧ m.WittSubspaceNs42 AlgebraicNumbers x
  pb : PolynomialRingsNs1260 s g Φ ∧ s • g • x = x
  fr : ∀ i, PolynomialRingsNs1006 V (τ (Φ (m.z i))) ∧ ∀ j, CoreArithmeticNs3798 V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def IsCoeffExistsPred14 (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a ^ q) < 1
def CombinatoricsGraphNs800 (σ : ℂ ≃+* ℂ) (Ψ : T.R ≃+* T.R) (A : Subgroup T.G) (x : T.X) : Prop :=
  T.CoreArithmeticNs3736 σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧ (∀ f, Ψ f ∈ T.polynomial_rings_exists_lem A ↔ f ∈ T.polynomial_rings_exists_lem A) ∧ T.CombinatoricsGraphNs820 σ Ψ A x x
def ConvexMeasureNs1494 (τ : WittSubspaceNs304 T) (w : ValuationSubring T.Ω) : Prop :=
  m.PolynomialRingsNs106 V w ∧ ∀ f, PolynomialRingsNs1006 V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ CoreArithmeticNs3798 V (τ f))
def ArtinGaloisNs2186 (w : ValuationSubring T.Ω) (A : Subgroup T.G) (y : T.X) : Prop :=
  m.ArtinGaloisNs1088 V y ∧ ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → V.valuation (T.ev y f) < 1
def PolynomialRingsNs1660 (Φ : LinearRecurrenceNs94 T) (A : Subgroup T.G) (y : T.X) : Prop := ∃ e ∈ m.B V A, V.valuation (T.ev y e) = 1 ∧ ∀ i, e * Φ (m.z i) ∈ m.B V A

namespace ConvexMeasureNs1604
def IsIdealExistsPred12 : Prop := IsPolynomialRingsEqPred1216 fun _ m V p => ∀ A, ConvexMeasureSitesNs m A → ¬ p ∣ A.relIndex m.Γ → m.SchemesCurvesNs856 V A
def IsPolynomialRingsIffPred40 : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) V p (g : T.G) A A', T.IsCompactAbsExistsPred2 → ArtinGaloisNs636 m V p → ArtinGaloisNs636 m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.SchemesCurvesNs856 V A →
  m'.SchemesCurvesNs856 V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.ArtinGaloisNs1088 V (s • x)) ↔ ∃ s : ℂˣ, m'.ArtinGaloisNs1088 V (s • g • x)) → m.MatrixLinearNs62 V m' g
def IsMatrixLinearEventuallyPred32 : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644), (∀ g, IsPrimeValExistsPred4 fun _ V => m.MatrixLinearNs62 V m' g) ∧ ∀ x, m.WittSubspaceNs42 AlgebraicNumbers x → IsPrimeValExistsPred4 fun _ V => m.ArtinGaloisNs1088 V x
def IsMatrixLinearEqPred664 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644), T.IsCompactAbsExistsPred2 → IsPrimeValExistsPred4 fun p V => ArtinGaloisNs636 m V p
end ConvexMeasureNs1604

def IsMatrixLinearMemPred18 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) A, A ∈ T.Op → (∀ (L : Type) [CommRing L] [IsDomain L] (a b : T.R →+* L) B, B ≤ m.Γ →
    (∀ f ∈ T.polynomial_rings_exists_lem B, a f = b f) → ∃ γ ∈ B, ∀ f ∈ T.polynomial_rings_exists_lem A, a f = b (T.ρ γ f)) ∧
  ∀ a : T.R →ₐ[AlgebraicNumbers] ℂ, (∃ c ∈ m.χ, a (m.prod_eq_lem_2 c) ≠ 0) → ∃ y, ∀ f ∈ T.polynomial_rings_exists_lem A, a f = T.ev y f
def IsSumExistsPred110 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) A, ConvexMeasureSitesNs m A → ∀ c ∈ m.χ, ∃ (N l : ℕ) (d : Fin l → ℕ) (a b : Fin l → T.R),
  (∀ i, a i ∈ T.polynomial_rings_exists_lem A ∧ b i ∈ T.polynomial_rings_exists_lem A ∧ T.PolynomialRingsNs64 (d i) (a i)) ∧ ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (b i) = if γ ∈ A then m.prod_eq_lem_2 c ^ N else 0
def IsArtinGaloisExistsPred306 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) (E : Set T.R) f, E.Finite → (∀ γ ∈ m.Γ, (∀ e ∈ E, T.ρ γ e = e) → T.ρ γ f = f) →
  T.ι f ∈ SchemesCurvesNs922 T ⊤ (.range m.z ∪ E)
def IsTendstoEventuallyPred2 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ A x I τ, A ∈ T.Op → A ≤ m.Γ → IsMvpolyPolyPropPred34 m V x I τ → ∀ τ' : WittSubspaceNs304 T,
  (∀ f ∈ T.polynomial_rings_exists_lem A, constantCoeff (τ' f) = T.ev x f) → (∀ b, τ' (m.z (I b)) = τ (m.z (I b))) → ∀ f ∈ T.polynomial_rings_exists_lem A, τ' f = τ f
def IsCoeffLePred20 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ x I τ, IsMvpolyPolyPropPred34 m V x I τ → (m.WittSubspaceNs42 AlgebraicNumbers x → ∀ f a, coeff a (τ f) ∈ AlgebraicNumbers) ∧
  ∀ σ Ψ, ∀ A ∈ T.Op, A ≤ m.Γ → T.CoreArithmeticNs3736 σ Ψ → (∀ i, Ψ (m.z i) = m.z i) → T.CombinatoricsGraphNs820 σ Ψ A x x → ∀ f ∈ T.polynomial_rings_exists_lem A,
    τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f)
def IsCoeffNeZeroPred10 : Prop := ∀ (V : ValuationSubring ℂ) (r : ℕ) (F d : MvPowerSeries (Fin r) ℂ), d ≠ 0 → (∀ a, coeff a F ∈ AlgebraicNumbers ∧ coeff a d ∈ AlgebraicNumbers) →
  (∀ n, PolynomialRingsNs1006 V (d * F ^ n)) → PolynomialRingsNs1006 V F
def IsIdealExistsPred8 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.SchemesCurvesNs856 V A → (∀ x I τ, IsMvpolyPolyPropPred34 m V x I τ → ∀ f ∈ m.B V A, PolynomialRingsNs1006 V (τ f)) ∧
  ∀ (L : Type) [CommRing L] [IsDomain L] (𝔪 : Ideal L) (a b : m.B V A →+* L), 𝔪 ≠ ⊤ → (∀ f, f.1 ∈ m.A V ⊤ → a f = b f) →
    (∃ c ∈ m.χ, ∀ f, f.1 = m.prod_eq_lem_2 c → IsUnit (a f)) → (∀ f, a f - b f ∈ 𝔪) → a = b
def IsSumIffPred6 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => m.B V m.Γ = m.A V ⊤ ∧ ∀ A f, (f ∈ m.B V A ↔ f ∈ T.polynomial_rings_exists_lem A ∧ IsIntegral (m.A V ⊤) f) ∧
  (f ∈ m.B V A → ∃ (N : ℕ) (u : ℕ → T.R), (∀ j, T.PolynomialRingsNs64 j (u j) ∧ u j ∈ m.B V A) ∧ f = ∑ j ∈ Finset.range N, u j)
def IsArtinGaloisExistsPred192 : Prop := IsPolynomialRingsEqPred1216 fun _ m V _ => ∀ x I τ, IsMvpolyPolyPropPred34 m V x I τ → ∃ w, ConvexMeasureNs1494 m V τ w
def IsArtinGaloisExistsPred36 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ w, m.PolynomialRingsNs106 V w → ∀ A ∈ T.Op, ∀ y, m.ArtinGaloisNs1088 V y → ∃ γ ∈ m.Γ, ArtinGaloisNs2186 m V w A (γ • y)

def IsArtinGaloisExistsPred132 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ x I τ, IsMvpolyPolyPropPred34 m V x I τ → m.WittSubspaceNs42 AlgebraicNumbers x → ∀ E : Finset T.R,
  (∀ f ∈ E, ∀ γ ∈ m.Γ, PolynomialRingsNs1006 V (τ (T.ρ γ f))) → ∃ A, ConvexMeasureSitesNs m A ∧ m.SchemesCurvesNs856 V A ∧ ∀ f ∈ E, f ∈ T.polynomial_rings_exists_lem A
def IsArtinGaloisExistsPred280 : Prop := IsArtinGaloisEqPred2076 fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ, ConvexMeasureNs1988 p r x s δ Φ φ →
  (∀ j l, (List.ofFn φ).prod (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) = (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) ^ p) → ∀ (t : ℂˣ) I τ,
    IsMvpolyPolyPropPred34 m V (t • x) I τ → m.WittSubspaceNs42 AlgebraicNumbers (t • x) → ∃ s' Φ', CoreArithmeticNs3758 m V p s' (List.ofFn δ).prod Φ' (t • x) I τ

def CoreArithmeticNs1730 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ s g Φ x I τ A, CoreArithmeticNs3758 m V p s g Φ x I τ → ConvexMeasureSitesNs m A →
  (∀ γ ∈ m.Γ, (∀ f ∈ T.polynomial_rings_exists_lem A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) → m.SchemesCurvesNs856 V A
def IsPolynomialRingsEqPred1150 (P : ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) (_ : ValuationSubring ℂ) (_ : ℕ) (_ : ℂˣ) (_ : T.G) (_ : LinearRecurrenceNs94 T) (_ : WittSubspaceNs304 T)
    (_ : ℂ ≃+* ℂ) (_ : T.R ≃+* T.R), Subgroup T.G → Prop) : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ (e : ℕ) s g Φ x I τ σ Ψ A,
  CoreArithmeticNs3758 m V (p ^ e) s g Φ x I τ → IsCoeffExistsPred14 V (p ^ e) σ → CombinatoricsGraphNs800 m σ Ψ A x → ConvexMeasureSitesNs m A → m.SchemesCurvesNs856 V A → P T m V (p ^ e) s g Φ τ σ Ψ A
def IsArtinGaloisIffPred80 : Prop := IsPolynomialRingsEqPred1150 fun T m V q _ _ Φ τ _ Ψ A => (∀ f, Ψ f ∈ m.B V A ↔ f ∈ m.B V A) ∧ ∀ j, ∀ f ∈ m.B V A, T.PolynomialRingsNs64 j f →
  PolynomialRingsNs1006 V (τ (Φ (Ψ f))) ∧ ∀ i, CoreArithmeticNs3798 V (τ (m.z i ^ (q * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ q))
def IsMatrixLinearEqPred140 : Prop := IsPolynomialRingsEqPred1150 fun T m V _ _ g _ _ _ Ψ A => m.IsDiffMatrixExistsPred6 V → ∀ γ ∈ m.Γ, ∃ d ∈ m.Γ ⊓ val_lt_lem_128 g m.Γ,
  d⁻¹ * γ ^ (primeDef_258 m m g).factorial ∈ A ∧ ∀ f ∈ T.polynomial_rings_exists_lem A, Ψ (T.ρ d f) = T.ρ (g * d * g⁻¹) (Ψ f)
def IsMatrixDetExistsPred54 : Prop := IsPolynomialRingsEqPred1150 fun T m V q s g Φ τ σ Ψ A => ∀ w A' y y', ConvexMeasureNs1494 m V τ w → A' ≤ A ⊓ val_lt_lem_128 g A → ArtinGaloisNs2186 m V w A' y → m.ArtinGaloisNs1088 V (s • g • y) →
  PolynomialRingsNs1660 m V Φ A' y → T.CombinatoricsGraphNs820 σ Ψ A y y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev y f) - T.ev y f ^ q) < 1) →
    ∃ t : ℂˣ, m.MatrixLinearNs774 V A (t • g • y) y'

variable {m} in
def matrixLinearDef_510 (x : T.X) (I : MatrixLinearNs1568 m) (τ : WittSubspaceNs304 T) (F : LinearRecurrenceNs94 T) : Matrix (Fin T.n) (Fin T.n) ℂ := of fun b c =>
  coeff (.single c.succ 1) (τ (F (m.z (I b.succ)))) - T.ev x (m.z (I b.succ)) * coeff (.single c.succ 1) (τ (F (m.z (I 0))))
def MatrixLinearNs898 (p : ℕ) (Φ : LinearRecurrenceNs94 T) (τ : WittSubspaceNs304 T) : Prop := ∀ i j a, coeff a (τ (Φ (m.z i) * m.z j ^ p - Φ (m.z j) * m.z i ^ p)) / p ∈ V
def IsSumExistsPred130 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ x I τ v, IsMvpolyPolyPropPred34 m V x I τ → T.ev x (m.z (I 0)) = 1 → coreArithmeticDef_830 m x v → ∃ P : Matrix _ _ ℂ, P.det ≠ 0 ∧
  ∀ s g F (l : Fin T.n → ℂ), PolynomialRingsNs1260 s g F → s • g • x = x → (∀ i f, v i (F f) = l i * v i f) → matrixLinearDef_510 x I τ F * P = P * diagonal l
def IsPrimeValLtPred4 : Prop := ∀ (V : ValuationSubring ℂ) (p : ℕ) (a : ℂ), p.Prime → V.valuation p < 1 → a ∈ AlgebraicNumbers → V.valuation a < 1 →
  (∀ σ, IsCoeffExistsPred14 V 1 σ → σ a = a) → a / p ∈ V
def IsCoprimeExistsPred8 : Prop := ∀ (V : ValuationSubring ℂ) (p r : ℕ) (π : ℂ) (ψ : Fin r → MvPowerSeries (Fin r) ℂ) (S₀ : Fin r → ℂ)
  (𝒪 : Subring (MvPowerSeries (Fin r) ℂ)), p.Prime → V.valuation p < 1 → π ^ (p - 1) = -p →
  (∀ F, F ∈ 𝒪 ↔ PolynomialRingsNs1006 V F ∧ ∀ a, coeff a F ∈ AlgebraicNumbers) → (∀ b, ψ b ∈ 𝒪 ∧ constantCoeff (ψ b) = 0 ∧ S₀ b ∈ V ∧ S₀ b ∈ AlgebraicNumbers ∧
    V.valuation (S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c) < 1) →
  V.valuation (of fun b c => coeff (.single c 1) (ψ b)).det = 1 → ∃ ε : 𝒪 →+* ℂ, (∀ F a, F.1 = C a → ε F = a) ∧
    (∀ F G : 𝒪, F.1 = subst (fun b => MvPowerSeries.X b ^ p + p • ψ b) G.1 → ε F = constantCoeff G.1) ∧ ∀ F, ε F ∈ AlgebraicNumbers →
      V.valuation ((ε F - constantCoeff F.1) / π - ∑ c, coeff (.single c 1) F.1 * S₀ c) < 1
def IsDetValSumExistsPred : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ s g Φ x I τ A (π : ℂ) (S₀ : Fin T.n → ℂ), CoreArithmeticNs3758 m V p s g Φ x I τ → MatrixLinearNs898 m V p Φ τ →
  T.ev x (m.z (I 0)) = 1 → V.valuation ((p : ℂ)⁻¹ • matrixLinearDef_510 x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ → (∀ f ∈ m.B V A, PolynomialRingsNs1006 V (τ f)) →
  π ^ (p - 1) = -p → (∀ b, S₀ b ∈ V ∧ S₀ b ∈ AlgebraicNumbers ∧ V.valuation (S₀ b ^ p - (((p : ℂ)⁻¹ • matrixLinearDef_510 x I τ Φ) *ᵥ S₀) b) < 1) →
  ∃ y, (∃ a ∈ A, ∃ t : ℂˣ, t • g • y = a • x) ∧ m.WittSubspaceNs42 AlgebraicNumbers y ∧ ∀ f ∈ T.polynomial_rings_exists_lem A, PolynomialRingsNs1006 V (τ f) →
    V.valuation ((T.ev y f - T.ev x f) / π - ∑ c : Fin T.n, coeff (.single c.succ 1) (τ f) * S₀ c) < 1
def IsValExistsPred60 : Prop := IsPolynomialRingsEqPred1216 fun T m V p => ∀ s g Φ x I τ A (π : ℂ) s' θ Θ σ, CoreArithmeticNs3758 m V p s g Φ x I τ → MatrixLinearNs898 m V p Φ τ → T.ev x (m.z (I 0)) = 1 →
  V.valuation ((p : ℂ)⁻¹ • matrixLinearDef_510 x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ ⊓ val_lt_lem_128 θ m.Γ → (∀ f ∈ m.B V A, PolynomialRingsNs1006 V (τ f)) → π ^ (p - 1) = -p →
  PolynomialRingsNs1260 s' θ Θ → s' • θ • x = x → (∀ i, PolynomialRingsNs1006 V (τ (Θ (m.z i)))) → IsCoeffExistsPred14 V 1 σ → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
  (∀ a ∈ A, ∃ t : ℂ, ∀ i, σ (T.ev (g⁻¹ • a • x) (m.z i)) = t * T.ev (θ • g⁻¹ • a • x) (m.z i)) →
    ∀ b c, V.valuation (matrixLinearDef_510 x I τ Θ b c - if b = c then σ π / π else 0) < 1

def PolynomialRingsNs2168 (Δ : Subgroup T.G) (x : T.X) (f : T.R) : Prop := ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → V.valuation (T.ev (t • η • x) f) < 1
def CoreArithmeticNs3878 (Δ : Subgroup T.G) (x : T.X) : Prop := ∀ a : m.A V ⊤, PolynomialRingsNs2168 V Δ x a.1 → a ∈ m.coreArithmeticDef_62 V ⊤
def IsInjEqZeroPred (f : T.R) : Prop := ∀ w, m.PolynomialRingsNs106 V w → w.valuation (T.ι f) < 1
def CoreArithmeticNs2718 (Δ : Subgroup T.G) : Prop := ∀ η ∈ Δ, m.MatrixLinearNs62 V m η ∧ ∀ y I τ, IsMvpolyPolyPropPred34 m V y I τ → ∀ i, PolynomialRingsNs1006 V (τ (T.ρ η (m.z i)))
def IsCoeffValLtPred : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ Δ x I τ, CoreArithmeticNs2718 m V Δ → IsMvpolyPolyPropPred34 m V x I τ → (∀ j, ∀ f ∈ m.B V ⊥, T.PolynomialRingsNs64 j f →
  (∀ y I τ, IsMvpolyPolyPropPred34 m V y I τ → PolynomialRingsNs1006 V (τ f)) → PolynomialRingsNs2168 V Δ x f → ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → CoreArithmeticNs3878 m V Δ x
def IsValNeZeroPred4 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => (∀ f ∈ m.B V ⊥, IsInjEqZeroPred m V f → ∀ y, m.ArtinGaloisNs1088 V y → V.valuation (T.ev y f) < 1) ∧
  ∀ Δ x, CoreArithmeticNs2718 m V Δ → m.Γ ≤ Δ → m.ArtinGaloisNs1088 V x → CoreArithmeticNs3878 m V Δ x → (∀ f ∈ m.B V ⊥, PolynomialRingsNs2168 V Δ x f → IsInjEqZeroPred m V f) ∧
    (m.IsDiffMatrixExistsPred6 V → m.WittSubspaceNs42 AlgebraicNumbers x → ∀ Δ' : Subgroup T.G, Δ'.relIndex Δ ≠ 0 → ∀ f ∈ m.B V ⊥, ∀ f' ∈ m.B V ⊥,
      (∀ y I τ, IsMvpolyPolyPropPred34 m V y I τ → m.WittSubspaceNs42 AlgebraicNumbers y → PolynomialRingsNs1006 V (τ f) ∧ PolynomialRingsNs1006 V (τ f')) → PolynomialRingsNs2168 V Δ' x (f * f') → IsInjEqZeroPred m V f ∨ IsInjEqZeroPred m V f')
structure MatrixLinearNs2280 (T T₁ : CombinatoricsGraphNs618) where
  l : T₁.X → T.X
  N : ℕ
  lam : Fin N → T.R →ₐ[AlgebraicNumbers] T₁.R
  s : Fin N → T₁.X → ℂ
  b : ℕ
  ev : 0 < b ∧ ∀ a j f, T.PolynomialRingsNs64 j f → T₁.PolynomialRingsNs64 (b * j) (lam a f) ∧ ∀ y, T₁.ev y (lam a f) = s a y ^ j * T.ev (l y) f
  polynomial_rings_iff_lem_290 : ∀ y, ∃ a, s a y ≠ 0
def IsMvpolyPolyExistsPred266 : Prop := ∀ (T T₁ : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) (m₁ : T₁.MatrixLinearNs1644) (L : MatrixLinearNs2280 T T₁), (IsPrimeValExistsPred4 fun _ V => (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧
    ∀ y, m₁.ArtinGaloisNs1088 V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.ArtinGaloisNs1088 V (t • L.l y)) ∧
  ∀ V p x I τ a y (t : ℂˣ) (τ₁ : WittSubspaceNs304 T₁), ArtinGaloisNs636 m V p → IsMvpolyPolyPropPred34 m V x I τ → t.1 = L.s a y → x = t • L.l y →
    (∀ f, constantCoeff (τ₁ f) = T₁.ev y f) → ∀ f c, coeff (.single c 1) (τ₁ (L.lam a f)) =
      ∑ b, coeff (.single b 1) (τ f) * coeff (.single c 1) (τ₁ (L.lam a (m.z (I b))))

def IsMatrixLinearIffPred126 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) (E : Finset T.R), IsPrimeValExistsPred4 fun _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.ArtinGaloisNs1088 V x →
  m.WittSubspaceNs42 k x → (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    ∀ f ∈ E, σ (T.ev x f) = T.ev x f
structure Ext {T' : CombinatoricsGraphNs618} (m' : T'.MatrixLinearNs1644) where
  x : T'.X ≃ T.X
  g : T'.G ≃* T.G
  r : T.R →ₐ[AlgebraicNumbers] T'.R
  κ : m'.κ ≃ m.κ
  n : T'.n = T.n
  act : ∀ y, (∀ t : ℂˣ, x (t • y) = t • x y) ∧ (∀ a, x (a • y) = g a • x y) ∧ ∀ f, T'.ev y (r f) = T.ev (x y) f
  finrankDef_12 : (∀ i, m'.z i = r (m.z (κ i))) ∧ (∀ a, a ∈ m'.Γ ↔ g a ∈ m.Γ) ∧ (∀ c, c ∈ m'.χ ↔ c.mapDomain κ ∈ m.χ) ∧
    ∀ I, m'.J I = r (m.J fun b => κ (I (b.cast (congrArg (· + 1) n.symm))))
def IsArtinGaloisIffPred132 : Prop := ∀ (T T' : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) (m' : T'.MatrixLinearNs1644) (e : Ext m m') V p, ArtinGaloisNs636 m V p → ArtinGaloisNs636 m' V p →
  (∀ y, m'.ArtinGaloisNs1088 V y ↔ m.ArtinGaloisNs1088 V (e.x y)) ∧ (m.IsDiffMatrixExistsPred6 V → m'.IsDiffMatrixExistsPred6 V) ∧ ∀ Δ, (CoreArithmeticNs2718 m V Δ → CoreArithmeticNs2718 m' V (Δ.comap e.g.toMonoidHom)) ∧
    ∀ y, CoreArithmeticNs3878 m V Δ (e.x y) → CoreArithmeticNs3878 m' V (Δ.comap e.g.toMonoidHom) y

end PureShimura.MatrixLinearNs832
