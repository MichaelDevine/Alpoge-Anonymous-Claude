import Proofs.ArtinGalois.ArtinGaloisNs1350AlgebraicNumbers

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618

section
variable {Ω : Type} [Field Ω] (K L : Subfield Ω) (w : ValuationSubring Ω)
def PolynomialRingsLemmasNs (N : ℕ) : Prop := K ≤ L ∧ ∃ b : Fin N → Ω, ∀ y ∈ L, y ∈ Submodule.span K (Set.range b)
def ArtinGaloisNs1148 (π : Ω) : Prop := π ∈ K ∧ π ≠ 0 ∧ w.valuation π < 1 ∧ (∀ a ∈ K, w.valuation a < 1 → w.valuation a ≤ w.valuation π) ∧
  ∀ y, ∃ j : ℕ, π ^ j * y ∈ w
def CoreArithmeticNs146 {f : ℕ} (x : Fin f → Ω) : Prop := (∀ i, x i ∈ L ∧ x i ∈ w) ∧ ∀ c : Fin f → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) →
  w.valuation (∑ i, c i * x i) < 1 → ∀ i, w.valuation (c i) < 1
def CombinatoricsGraphNs72 (p : ℕ) (π : Ω) {ι : Type} (t : ι → Ω) : Prop := (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
  (∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y ^ p - a) < 1) ∧ ∃ b, ∀ a ∈ K, 1 ≤ w.valuation (t b - a)
end
def IsCompactNormExistsPred : Prop := ∀ (Ω : Type) [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) y, (∀ i, P.coeff i ∈ S ∧
  P.coeff i ∈ w) → (∃ i, w.valuation (P.coeff i) = 1) → P.eval y = 0 → y ∈ w → ∃ s ∈ Subring.closure (insert y (S : Set Ω)),
    w.valuation s = 1 ∧ ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O
def PolynomialRingsNs1144 : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) N, PolynomialRingsLemmasNs K L N → ∀ (r : ℕ) (w : Fin r → ValuationSubring Ω)
  (f : Fin r → ℕ) (x : ∀ i, Fin (f i) → Ω), (∀ i j, ∀ a ∈ K, a ∈ w i → a ∈ w j) →
  (∀ i j, (∀ y ∈ L, y ∈ w i ↔ y ∈ w j) → i = j) → (∀ i, CoreArithmeticNs146 K L (w i) (x i)) → ∑ i, f i ≤ N
def IsPolynomialRingsExistsPred34 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π N, PolynomialRingsLemmasNs K L N → ArtinGaloisNs1148 K w π → ∀ θ : Ω →+ Ω,
  (∀ a ∈ L, ∀ b ∈ L, a ∈ w → b ∈ w → θ (a * b) - a * θ b - b * θ a ∈ w) → (∀ a ∈ K, a ∈ w → θ a ∈ w) →
    ∃ C : ℕ, ∀ y ∈ L, y ∈ w → π ^ C * θ y ∈ w
def IsFinrankLePred58 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π (p : ℕ), p.Prime → PolynomialRingsLemmasNs K L (p + 1) → ArtinGaloisNs1148 K w π →
  w.valuation p < 1 → ∀ (r : ℕ) (D : Fin r → Derivation ℤ Ω Ω) (t : Fin r → Ω), (∀ i, D i π = 0 ∧ t i ∈ L ∧ t i ∈ w ∧
    ∀ a ∈ K, a ∈ w → D i a ∈ w) → w.valuation (p * (of fun i b => D i (t b)).det) ≤ 1 ∧
  (w.valuation (p * (of fun i b => D i (t b)).det) = 1 → CombinatoricsGraphNs72 K L w p π t ∧ ∀ P : MvPolynomial (Fin r) ℤ,
    w.valuation (MvPolynomial.aeval t P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)

variable {T : CombinatoricsGraphNs618} (m m' : T.MatrixLinearNs1644) (V : ValuationSubring ℂ)
abbrev MatrixLinearNs1568 := Fin (T.n + 1) → m.κ
abbrev PolynomialRingsNs8 (T : CombinatoricsGraphNs618) (R : Type) := MvPowerSeries (Fin (T.n + 1)) R
def ArtinGaloisNs636 (p : ℕ) : Prop := p.Prime ∧ ∃ K π s, m.PolynomialRingsNs30 K ∧ m.CoreArithmeticNs3170 V K π s p
def complexAnalyticDef_2 (c : m.κ →₀ ℕ) (I : MatrixLinearNs1568 m) : T.R := m.prod_eq_lem_2 c * (m.z (I 0) * m.J I)
def sumDef_210 (x : T.X) (I : MatrixLinearNs1568 m) (τ : T.R →ₐ[AlgebraicNumbers] PolynomialRingsNs8 T ℂ) : Prop :=
  (∀ f, constantCoeff (τ f) = T.ev x f) ∧ ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b
def PolynomialRingsNs1006 {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, coeff a F ∈ V
def CoreArithmeticNs3798 {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, V.valuation (coeff a F) < 1
def IsMvpolyPolyPropPred34 (x : T.X) (I : MatrixLinearNs1568 m) (τ : T.R →ₐ[AlgebraicNumbers] PolynomialRingsNs8 T ℂ) : Prop :=
  m.ArtinGaloisNs1088 V x ∧ (∃ c ∈ m.χ, V.valuation (T.ev x (complexAnalyticDef_2 m c I)) = 1) ∧ sumDef_210 m x I τ
def PolynomialRingsNs1260 (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R) : Prop := ∀ x f, T.ev x (Φ f) = T.ev (s • g • x) f
def matrixLinearDef_962 (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R) (w : ValuationSubring T.Ω) : ValuationSubring T.Ω := w.comap (T.ext Φ.toRingEquiv).toRingHom
def SchemesCurvesNs922 (T : CombinatoricsGraphNs618) (K : IntermediateField ℚ ℂ) (u : Set T.R) : Subfield T.Ω := .closure (T.ι '' ((T.IsAbelianHeightsLePred24 ⊤ K : Set T.R) ∪ u))
abbrev combinatoricsGraphDef_36 (T : CombinatoricsGraphNs618) (a : AlgebraicNumbers) : T.Ω := T.ι (algebraMap AlgebraicNumbers T.R a)
def MatrixLinearNs1324 (P : IntermediateField ℚ ℂ → AlgebraicNumbers → Prop) : Prop := ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
  FiniteDimensional ℚ K → ∀ π : AlgebraicNumbers, π.1 ∈ K → π ≠ 0 → V.valuation π.1 < 1 → (∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V) → P K π
def IsPolynomialRingsEqPred1216 (P : ∀ (T : CombinatoricsGraphNs618) (_ : T.MatrixLinearNs1644), ValuationSubring ℂ → ℕ → Prop) : Prop := ∀ T m V p, ArtinGaloisNs636 m V p → P T m V p

def IsFinrankEqPred26 : Prop := ∀ T : CombinatoricsGraphNs618, (∀ f, (∀ x, T.ev x f = 0) → f = 0) ∧ (∃ γ : T.R →ₐ[AlgebraicNumbers] Polynomial T.R,
  ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f) ∧ ∀ (s : ℂˣ) (g : T.G), s.1 ∈ AlgebraicNumbers → ∃ Φ, PolynomialRingsNs1260 s g Φ
def cardSumZmodDef : Prop := IsPolynomialRingsEqPred1216 fun T m V p => (∃ w, m.PolynomialRingsNs106 V w) ∧ (∀ f : T.R, (∃ j : ℕ, IsIntegral (m.A V ⊤) (p ^ j * f)) ∧
    ((∀ w, m.PolynomialRingsNs106 V w → T.ι f ∈ w) → IsIntegral (m.A V ⊤) f) ∧ (IsIntegral (m.A V ⊤) f → ∃ N : ℕ,
      ∀ w, m.PolynomialRingsNs106 V w → w.valuation (T.ι f) < 1 → w.valuation (T.ι f) ^ N ≤ w.valuation p)) ∧
  ∀ w, m.PolynomialRingsNs106 V w → ∀ y, ∃ c : AlgebraicNumbers, w.valuation y = w.valuation (combinatoricsGraphDef_36 T c)
def PolynomialRingsNs1888 : Prop := IsPolynomialRingsEqPred1216 fun _ m V p => ∀ (L : Type) [Field L] (χ : m.A V ⊤ →+* L) (y : Fin (_ + 1) → m.A V ⊤) (I : MatrixLinearNs1568 m),
  (∀ b, (y b).1 = m.z (I b)) → (∀ a ∈ m.coreArithmeticDef_62 V ⊤, χ a = 0) → (∀ P : MvPolynomial _ ℤ, χ (MvPolynomial.aeval y P) = 0 →
    ∀ μ, (p : ℤ) ∣ P.coeff μ) → ∀ a, χ a = 0 → a ∈ m.coreArithmeticDef_62 V ⊤
def IsArtinGaloisEqPred1428 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ c ∈ m.χ, ∀ I (M : Type) [AddCommGroup M],
  (∀ [Module T.R M] (δ : T.R →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) → (∀ a, δ (algebraMap AlgebraicNumbers T.R a) = 0) →
    (∀ b, δ (m.z (I b)) = 0) → ∀ f, ∃ N : ℕ, complexAnalyticDef_2 m c I ^ N • δ f = 0) ∧
  ∀ [Module (m.A V ⊤) M] (δ : m.A V ⊤ →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) →
    (∀ a, a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ ∨ a.1 ∈ Set.range (m.z ∘ I) → δ a = 0) → ∀ f h : m.A V ⊤, h.1 = complexAnalyticDef_2 m c I → ∃ N : ℕ, h ^ N • δ f = 0
structure CoreArithmeticNs1748 (c : m.κ →₀ ℕ) (I : MatrixLinearNs1568 m) (Θ : T.Ω →+* PolynomialRingsNs8 T T.Ω) : Prop where
  c0 : ∀ y, constantCoeff (Θ y) = y
  cs : ∀ a, Θ (combinatoricsGraphDef_36 T a) = C (combinatoricsGraphDef_36 T a)
  co : ∀ b, Θ (T.ι (m.z (I b))) = C (T.ι (m.z (I b))) + X b
  reg : ∀ f a, ∃ (N : ℕ) (g : T.R), T.ι (complexAnalyticDef_2 m c I ^ N) * coeff a (Θ (T.ι f)) = T.ι g ∧ (f ∈ m.A V ⊤ → g ∈ m.A V ⊤)
  ev : ∀ x, T.ev x (complexAnalyticDef_2 m c I) ≠ 0 → ∃ τ, sumDef_210 m x I τ ∧ ∀ f a h g, T.ι h * coeff a (Θ (T.ι f)) = T.ι g →
    T.ev x h * coeff a (τ f) = T.ev x g
def IsDetExistsPred2 : Prop := IsPolynomialRingsEqPred1216 fun _ m V _ => ∀ c ∈ m.χ, ∀ I, complexAnalyticDef_2 m c I ≠ 0 → ∃ Θ, CoreArithmeticNs1748 m V c I Θ
def IsMatrixLinearEqPred912 : Prop := IsPolynomialRingsEqPred1216 fun T m _ _ => ∀ c ∈ m.χ, ∀ x I τ, T.ev x (complexAnalyticDef_2 m c I) ≠ 0 → sumDef_210 m x I τ → ∀ (r : ℕ)
  (σ : T.R →ₐ[AlgebraicNumbers] MvPowerSeries (Fin r) ℂ), (∀ f, constantCoeff (σ f) = T.ev x f) →
    ∀ f, σ f = subst (fun b => σ (m.z (I b)) - C (T.ev x (m.z (I b)))) (τ f)
def AbsStruct34 : Prop := IsPolynomialRingsEqPred1216 fun _ m V _ => ∀ x, (m.ArtinGaloisNs1088 V x → ∃ I τ, IsMvpolyPolyPropPred34 m V x I τ) ∧ ∀ I τ, IsMvpolyPolyPropPred34 m V x I τ →
  ∀ a : m.A V ⊤, PolynomialRingsNs1006 V (τ a.1) ∧ (CoreArithmeticNs3798 V (τ a.1) ↔ a ∈ m.coreArithmeticDef_62 V ⊤)
def MvpolyPolyMatrixStruct36 : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) s g Φ s' g' Φ' (a a' : AlgebraicNumbers), T.IsCompactAbsExistsPred2 → PolynomialRingsNs1260 s g Φ → PolynomialRingsNs1260 s' g' Φ' → a.1 = s.1 → a'.1 = s'.1 →
  ∀ (I : MatrixLinearNs1568 m) (I' : MatrixLinearNs1568 m') (D : Fin (T.n + 1) → Derivation ℤ T.Ω T.Ω), (of fun i b => D i (T.ι (Φ (m.z (I b))))) = 1 →
    combinatoricsGraphDef_36 T a * T.ι (Φ' (m'.J I')) = combinatoricsGraphDef_36 T a' * T.ι (Φ (m.J I)) * (of fun i b => D i (T.ι (Φ' (m'.z (I' b))))).det ^ T.k
def CoreArithmeticNs2850 : Prop := (∀ (T : CombinatoricsGraphNs618) V (p : ℕ) P, p.Prime → V.valuation p < 1 → MatrixLinearNs1324 V P → ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ SchemesCurvesNs922 T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ SchemesCurvesNs922 T K (u i)) ∧
  IsPolynomialRingsEqPred1216 fun T m V _ => ∀ A ∈ T.Op, ∀ u ⊆ T.polynomial_rings_exists_lem A, u.Finite → MatrixLinearNs1324 V fun K π =>
    PolynomialRingsLemmasNs (SchemesCurvesNs922 T K (.range m.z)) (SchemesCurvesNs922 T K (.range m.z ∪ u)) (A.relIndex m.Γ) ∧
      ∀ w, m.PolynomialRingsNs106 V w → ArtinGaloisNs1148 (SchemesCurvesNs922 T K (.range m.z)) w (combinatoricsGraphDef_36 T π) ∧ ∀ y ∈ SchemesCurvesNs922 T K (.range m.z), y ∈ w →
        ∃ a b : m.A V ⊤, b ∉ m.coreArithmeticDef_62 V ⊤ ∧ y * T.ι b.1 = T.ι a.1

end PureShimura.SchemesCurvesNs
