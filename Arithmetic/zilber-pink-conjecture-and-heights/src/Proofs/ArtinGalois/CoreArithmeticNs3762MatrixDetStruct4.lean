import Proofs.SchemesCurves.CoreArithmeticNs3762MatrixLinearNs510

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix MvPolynomial NumberField

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (s : WittSubspaceNs8) (K : IntermediateField ℚ ℂ) (N : ℕ)
structure MatrixDetStruct4 where
  R : Type
  [ring : CommRing R]
  dom : IsDomain R
  o : 𝓞 K →+* R
  un : IsUnit (N : R)
  t : Fin s.m → R
  measurableDef_2 : (eval₂Hom o t).Etale
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → IsPolynomialRingsEqPred490 s.N R
  polynomial_rings_eq_of_inj_lem_26 : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  sumDef_80 : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  i : Fin (C.r 3)
  f : Fin (C.r 3) → R
  polynomial_rings_prop_of_mvpoly_poly_lem_412 : ∃ T ∈ C.𝒯 3, ∀ j ∈ T, IsUnit (f j)
  eta : ∃ h : Rˣ, h.1 ∈ Subring.closure (Set.range o ∪ Set.range f) ∧
    (Subring.closure (insert h⁻¹.1 (Set.range o ∪ Set.range f))).subtype.Etale
  ArtinGaloisNs2186 : (R →+* ℂ) → IsPolynomialRingsEqPred490 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  all : ∀ x, (∃ y E, ArtinGaloisNs2186 x y E) ↔ ∀ a, x (o a) = (a : K)
  fr : ∀ x y E, ArtinGaloisNs2186 x y E → y ∈ D.X ∧ Frame s y E ∧ (∀ j, x (f j) * C.θ 3 y i = C.θ 3 y j) ∧ ∀ y' E', ArtinGaloisNs2186 x y' E' ↔
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  sum_eq_of_diff_lem : ∀ x y E w, ArtinGaloisNs2186 x y E → D.ArtinGaloisNs2220 w → w 0 = y → ∃ (ξ : ℂ → R →+* ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), ξ 0 = x ∧ F 0 = E ∧
    ∀ᶠ z in nhds (0 : ℂ), ArtinGaloisNs2186 (ξ z) (w z) (F z) ∧ (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
      ((ad s.L ℂ (∑ j, deriv (ξ · (t j)) z • fun c' => ξ z (A j c')) * F z) c k) z
attribute [instance] MatrixDetStruct4.ring
variable {K N}
structure CoreArithmeticNs912 (𝒢 : Set (MatrixDetStruct4 C s K N)) : Prop where
  fin : 𝒢.Finite ∧ FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K
  gen : ∀ y ∈ D.X, ∃ g ∈ 𝒢, ∃ x E, g.ArtinGaloisNs2186 x y E
  polynomial_rings_iff_lem_290 : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : CoreArithmeticNs226 p) y, IsArtinGaloisExistsPred334 v C y → ∃ g ∈ 𝒢, ∃ x E, g.ArtinGaloisNs2186 x y E ∧ ∀ r, x r ∈ v.V
  galois_mem_lem_4 : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ (σ : ℂ ≃+* ℂ) d α β x x' y y' E E' F F' u u' (c : CoreArithmeticNs1920 s.N ℂ), (∀ a ∈ K, σ a = a) → ArtinGaloisNs3002 D D d α →
    C.SchemesCurvesNs244 σ y y' u → C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 β y') u' → CoreArithmeticNs2200 u u' α β → g.ArtinGaloisNs2186 x y E → g'.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E' →
    g.ArtinGaloisNs2186 (σ.toRingHom.comp x) y' F → g'.ArtinGaloisNs2186 (σ.toRingHom.comp x') (mvpoly_poly_eq_lem_4 β y') F' → E' * coeff_deg_sum_mem_lem α = c * E → F' * coeff_deg_sum_mem_lem β = c.map σ * F
  int : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : CoreArithmeticNs226 p), ∀ d ∈ IsSumEqZeroPred4 D.n p, ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ α x x' y E E' (c : CoreArithmeticNs1920 s.N ℂ),
    ArtinGaloisNs3002 D D d α → g.ArtinGaloisNs2186 x y E → g'.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E' → (∀ r, x r ∈ v.V) → (∀ r, x' r ∈ v.V) → E' * coeff_deg_sum_mem_lem α = c * E → ∀ i j, c i j ∈ v.V
variable {p : ℕ} [Fact p.Prime] (v : CoreArithmeticNs226 p) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l)
structure ArtinGaloisStruct564 (𝒢 : Set (MatrixDetStruct4 C s K N)) (δ : CoreArithmeticNs1920 D.n ℚ) (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M))
    (Φ : ∀ {M} (a : ComplexAnalyticNs64 v C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R) : Prop extends SchemesCurvesStruct226 v C s H δ 𝒜 Φ where
  cont_mem_lem_26 : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.ArtinGaloisNs2186 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.ArtinGaloisNs2186 ξ y' E' ↔ g.ArtinGaloisNs2186 (v.V.subtype.comp (ξ.comp j)) y' E'
  val_lt_lem_294 : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', SchemesCurvesNs6 a i f → SchemesCurvesNs6 b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (val_fld_48 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = val_fld_48 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = val_fld_48
def IsPrimeValExistsPred16 (S : WittSubspaceNs1120) : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), s.L = H.L ∧ MatrixLinearNs1452.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ CoreArithmeticNs912 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, ArtinGaloisStruct564 (S.C D) s v H 𝒢 δ 𝒜 Φ))
def IsCardNcardAbsIffPred : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun H c Λ => ∀ (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ) ν (s : Finset _), c < p → ϖ.1 = p →
  (∀ i, |H.wt i ⬝ᵥ ν| ≤ 1) → (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν = 1) → Set.encard {S : Set (CoreArithmeticNs1920 _ ℚ_[p]) |
    ∃ k ∈ MatrixLinearNs1452.G H Λ (PadicInt.subring p), S = (k * H.tensorPower ν ϖ * ·) '' MatrixLinearNs1452.G H Λ (PadicInt.subring p)} < (2 * p ^ s.card : ℕ)

end PureShimura.CoreArithmeticNs3762
