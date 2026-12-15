import Proofs.ZetaLSeries.PureShimuraPolynomialRingsNs6
import Proofs.PolynomialRings.Count2PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.N
open Matrix Complex Filter Topology PureShimura.PolynomialRingsNs280
variable (D : PolynomialRingsNs280)

def matrix_linear_le_of_matrix_lem_2 (R : Type) [CommRing R] (x x' : IsPolynomialRingsEqPred490 D.n R) : IsPolynomialRingsEqPred490 D.n R := ad D.L R x *ᵥ x'
def MatrixLinearNs34 {R : Type} [CommRing R] (g : CoreArithmeticNs1920 D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def IsTensorLiouvilleMemPred2 (g : CoreArithmeticNs1920 D.n ℂ) (x y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ (mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x) = mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x
def mvpolyPolyDef_720 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2
abbrev CoreArithmeticNs2252 (n : ℕ) := Fin n → Fin n → ℂ

def PolynomialRingsMapsNs : Prop := ∀ D : PolynomialRingsNs280, (∀ y₁ ∈ D.X, ContinuousOn (D.co y₁) D.X ∧ ∀ y ∈ D.X, D.pm y₁ *ᵥ D.co y₁ y = D.co y₁ y ∧
    D.SchemesCurvesNs116 (D.co y₁ y) y₁ y ∧ (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 ∧
    ∀ O ∈ 𝓝[D.X] y, D.co y₁ '' O ∈ 𝓝[{ξ | D.pm y₁ *ᵥ ξ = ξ}] D.co y₁ y) ∧
  ∀ Z : IsPolynomialRingsEqPred490 D.n ℝ, MatrixLinearNs34 D (NormedSpace.exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, NormedSpace.exp (ad D.L ℝ Z) *ᵥ y ∈ D.X
def IsArtinGaloisExistsPred448 : Prop := ∀ D : PolynomialRingsNs280, (∀ Z, ad D.L ℂ Z ^ 3 = 0 → MatrixLinearNs34 D (D.e2 Z)) ∧
  (∀ (a : D.MatrixLinearNs1498) z z', D.e2 (a.sumDef_266 (z + z')) = D.e2 (a.sumDef_266 z) * D.e2 (a.sumDef_266 z')) ∧ ∀ x ∈ D.X, MatrixLinearNs34 D (mvpolyPolyDef_720 D x) ∧
    (∀ ξ, D.pm x *ᵥ ξ = ξ → ad D.L ℂ ξ ^ 3 = 0) ∧
    (∀ v : CoreArithmeticNs1920 D.n ℝ, D.WittSubspacePointsNs4 (v.map ofReal) x → v * ad D.L ℝ x = ad D.L ℝ x * v) ∧ ∀ g y, MatrixLinearNs34 D g → IsTensorLiouvilleMemPred2 D g x y →
      (∀ y', IsTensorLiouvilleMemPred2 D g x y' → y' = y) ∧ (∀ g' y', MatrixLinearNs34 D g' → (IsTensorLiouvilleMemPred2 D g' y y' ↔ IsTensorLiouvilleMemPred2 D (g' * g) x y')) ∧
      ∀ v, D.WittSubspacePointsNs4 v y ↔ D.WittSubspacePointsNs4 (g⁻¹ * v * g) x
def IsAbsExistsPred366 : Prop := ∀ D : PolynomialRingsNs280, ∀ y₀ ∈ D.X, ∀ y₁ ∈ D.X, ∃ Φ : CoreArithmeticNs2252 D.n → IsPolynomialRingsEqPred490 D.n ℂ, AnalyticAt ℂ Φ (1 : CoreArithmeticNs1920 D.n ℂ) ∧
  (∀ Z, y₀ = y₁ → fderiv ℂ Φ (1 : CoreArithmeticNs1920 D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z) ∧ ∀ O ∈ 𝓝[D.X] y₁,
    ∀ᶠ g in 𝓝 (1 : CoreArithmeticNs1920 D.n ℂ), MatrixLinearNs34 D g → ∃ y ∈ O, IsTensorLiouvilleMemPred2 D g y₁ y ∧ D.co y₀ y = Φ g
def IsConvexMeasureEqPred46 : Prop := PolynomialRingsMapsNs → IsArtinGaloisExistsPred448 → IsAbsExistsPred366
def IsSumEventuallyPred8 : Prop := ∀ (D : PolynomialRingsNs280) (a : D.MatrixLinearNs1498), ∀ x₀ ∈ D.X, ∃ (k : ℕ) (ξ : Fin k → IsPolynomialRingsEqPred490 D.n ℂ), (∀ i, D.pm x₀ *ᵥ ξ i = ξ i) ∧
  (∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.X] x₀, ∃ p ∈ O,
    IsTensorLiouvilleMemPred2 D (D.e2 (a.sumDef_266 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x) ∧
  ∃ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ p ∈ O, ∀ p' ∈ O, ∀ x,
    IsTensorLiouvilleMemPred2 D (D.e2 (a.sumDef_266 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x → IsTensorLiouvilleMemPred2 D (D.e2 (a.sumDef_266 p'.1) * D.e2 (∑ i, p'.2 i • ξ i)) x₀ x → p = p'
def IsTensorLiouvilleEqPred38 : Prop := PolynomialRingsMapsNs → IsArtinGaloisExistsPred448 → IsAbsExistsPred366 → IsSumEventuallyPred8
def IsNormAbsSumExistsPred {D : PolynomialRingsNs280} (a : D.MatrixLinearNs1498) (B : ℝ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ a.K,
  D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def IsTensorLiouvilleExistsPred64 : Prop := ∀ (D : PolynomialRingsNs280) (a : D.MatrixLinearNs1498), ∃ B, a.set ⊆ IsNormAbsSumExistsPred a B
def IsAnalyticExpEventuallyPred : Prop := IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ a : D.MatrixLinearNs1498, ∀ x₀ ∈ a.K, ∃ η : ℝ, 0 < η ∧
  ∃ Θ : (Fin a.m → ℂ) × IsPolynomialRingsEqPred490 D.n ℂ → κ → ℂ, AnalyticOnNhd ℂ Θ (Metric.ball 0 (Real.exp (Real.pi * η / M)) ×ˢ
    Metric.ball (D.co D.y₀ x₀) η) ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y →
      MatrixLinearNs2372.ConvexMeasureNs1122 (Θ (fun j => MatrixLinearNs2372.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
def polynomial_rings_eq_lem_4150 : Prop := MatrixLinearNs2372.Count2.IsMvpolyPolyAbsExistsPred20 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → IsArtinGaloisExistsPred448 → IsAbsExistsPred366 → IsSumEventuallyPred8 → IsTensorLiouvilleExistsPred64 → IsAnalyticExpEventuallyPred → MvpolyPolyIdealStruct166

def TendstoAbsSumStruct : Prop := ∀ (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ), ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
  (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
    (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop)
structure FilteredRingGrading (W : ℤ → MatrixLinearNs1520 D.n) : Prop where
  anti : Antitone W
  coreArithmeticDef_324 : ∃ b, W b = ⊥ ∧ W (-b) = ⊤
  matrix_linear_le_of_matrix_lem_2 : ∀ b c, ∀ x ∈ W b, ∀ x' ∈ W c, matrix_linear_le_of_matrix_lem_2 D ℚ x x' ∈ W (b + c)
  dual : ∀ b x, x ∈ W (-b) ↔ ∀ x' ∈ W (b + 1), x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x' = 0
structure ConvexMeasureNs1308 (W : ℤ → MatrixLinearNs1520 D.n) (y H : IsPolynomialRingsEqPred490 D.n ℝ) (f : ℤ →₀ IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  mem : y ∈ D.X ∧ H ∈ D.pp y
  matrixLinearDef_1292 : ∀ b, ∀ x ∈ matrixLinearDef_666 (W b), matrix_linear_le_of_matrix_lem_2 D ℝ H x - (b : ℝ) • x ∈ matrixLinearDef_666 (W (b + 1))
  cmp : (f.sum fun _ x => x) = y ∧ ∀ b, matrix_linear_le_of_matrix_lem_2 D ℝ H (f b) = (b : ℝ) • f b
def IsExpMonoSuppEventuallyPred : Prop := ∀ (D : PolynomialRingsNs280) P (c : ℝ) (𝒰 : Ultrafilter (IsPolynomialRingsEqPred490 D.n ℝ)), 0 < c → (∀ᶠ y in (𝒰 : Filter _), D.PolynomialRingsNs6 P c y) →
  ∃ W y₁ H f, FilteredRingGrading D W ∧ ConvexMeasureNs1308 D W y₁ H f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in (𝒰 : Filter _), ∃ Z ∈ matrixLinearDef_666 (W 0), ‖Z‖ < ε ∧
    ∃ φ : ℤ → ℝ, MonotoneOn φ (insert 0 f.support) ∧ (∀ b, φ (-b) = -φ b) ∧
      y = NormedSpace.exp (ad D.L ℝ Z) *ᵥ f.sum fun b x => Real.exp (φ b) • x
def IsTensorLiouvilleEqPred50 : Prop := MatrixLinearNs2372.ArtinGaloisNs46 → PolynomialRingsMapsNs → IsArtinGaloisExistsPred448 → IsAbsExistsPred366 → TendstoAbsSumStruct → IsExpMonoSuppEventuallyPred
structure ConvexMeasureNs1588 (y : IsPolynomialRingsEqPred490 D.n ℝ) {ι : Type} [Fintype ι] (e : ι → IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  polynomialRingsDef_124 : ∀ i j, matrix_linear_le_of_matrix_lem_2 D ℝ (e i) (e j) = 0 ∧ (i ≠ j → matrix_linear_le_of_matrix_lem_2 D ℝ (e i) (mvpolyPolyDef_720 D y *ᵥ e j) = 0)
  IsCombinatoricsGraphLtPred14 : ∀ i, matrix_linear_le_of_matrix_lem_2 D ℝ (y - ∑ j, (e j + mvpolyPolyDef_720 D y *ᵥ e j)) (e i) = 0
  sl2 : ∀ i, matrix_linear_le_of_matrix_lem_2 D ℝ (matrix_linear_le_of_matrix_lem_2 D ℝ (e i) (mvpolyPolyDef_720 D y *ᵥ e i)) (e i) = -(2 : ℝ)⁻¹ • e i
  nil : ∀ s t : Finset ι, Disjoint s t → ad D.L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, mvpolyPolyDef_720 D y *ᵥ e i) ^ 3 = 0
def InjStruct50 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∀ H ∈ D.pp y, ∃ (r : ℕ) (e : Fin r → IsPolynomialRingsEqPred490 D.n ℝ) (l : Fin r → ℝ), StrictAnti l ∧
  (∀ i, 0 < l i ∧ e i ≠ 0) ∧ ConvexMeasureNs1588 D y e ∧ H = ∑ i, (-2 * l i) • matrix_linear_le_of_matrix_lem_2 D ℝ (e i) (mvpolyPolyDef_720 D y *ᵥ e i)
def IsAbsSumExistsPred12 : Prop := ∀ (D : PolynomialRingsNs280) (ι : Type) [Fintype ι] (e : ι → IsPolynomialRingsEqPred490 D.n ℝ), ∀ y ∈ D.X, ConvexMeasureNs1588 D y e →
  ∀ (m : ι → ℝ) x, x ≠ 0 → (∀ i, matrix_linear_le_of_matrix_lem_2 D ℝ ((-4 : ℝ) • matrix_linear_le_of_matrix_lem_2 D ℝ (e i) (mvpolyPolyDef_720 D y *ᵥ e i)) x = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, (∃ k : ℤ, m i = k) ∧ (m i < 0 → matrix_linear_le_of_matrix_lem_2 D ℝ (e i) x ≠ 0)
def IsSumLtPred2 : Prop := ∀ (D : PolynomialRingsNs280) (ι : Type) [Fintype ι] (e : ι → IsPolynomialRingsEqPred490 D.n ℝ) (t : ι → ℝ), ∀ y ∈ D.X, ConvexMeasureNs1588 D y e →
  (∀ i, 0 < t i) → D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (∑ i, (-2 * (t i - 1)) • e i)) y
    (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • mvpolyPolyDef_720 D y *ᵥ e i))
def top {D : PolynomialRingsNs280} (f : ℤ →₀ IsPolynomialRingsEqPred490 D.n ℝ) (b : ℤ) : IsPolynomialRingsEqPred490 D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
def MatrixStruct18 : Prop := ∀ (D : PolynomialRingsNs280) W y H f, FilteredRingGrading D W → ConvexMeasureNs1308 D W y H f → ∃ (U : ℤ → MatrixLinearNs1520 D.n) (η : ℝ), 0 < η ∧ Antitone U ∧
  (∀ x ∈ U 1, ∀ x' ∈ U 1, matrix_linear_le_of_matrix_lem_2 D ℚ x x' = 0 ∧ ∀ x'' ∈ U 1, ad D.L ℚ x * ad D.L ℚ x' * ad D.L ℚ x'' = 0) ∧
  (∀ b, 0 < b → top f b ∈ matrixLinearDef_666 (U b) ∧ ∀ z ∈ W 0, ∀ x ∈ U b, matrix_linear_le_of_matrix_lem_2 D ℚ z x ∈ U b) ∧ ∀ Y ∈ PointedCone.hull ℝ
    {N | ∃ b, 0 < b ∧ N ∈ matrixLinearDef_666 (U b) ∧ ‖N - top f b‖ < η}, ∀ Y' ∈ matrixLinearDef_666 (U 1), ‖Y'‖ < η → ∃ y', D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (Y + Y')) y y'
def IsMatrixLinearEqPred420 : Prop := IsArtinGaloisExistsPred448 → InjStruct50 → IsAbsSumExistsPred12 → IsSumLtPred2 → MatrixStruct18
def IsTensorLiouvilleExistsPred38 : Prop := PolynomialRingsMapsNs → IsArtinGaloisExistsPred448 → IsAbsExistsPred366 → IsExpMonoSuppEventuallyPred → InjStruct50 → IsSumLtPred2 → MatrixStruct18 → ∀ (D : PolynomialRingsNs280) P (c : ℝ), 0 < c →
  ∃ (𝒞 : Set D.MatrixLinearNs1498) (B : ℝ), 𝒞.Finite ∧ ∀ y, D.PolynomialRingsNs6 P c y → ∃ a ∈ 𝒞, y ∈ IsNormAbsSumExistsPred a B

def IsMatrixExistsPred210 : Prop := ∀ (n : ℕ) (s : Set (Fin n)) (R : ℝ) (f : (Fin n → ℂ) → ℂ),
  DifferentiableOn ℂ f {q ∈ Metric.ball 0 R | ∀ j ∈ s, q j ≠ 0} →
  (∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → ∀ j ∈ s, Tendsto (fun w => w * f (Function.update q j w)) (𝓝[≠] 0) (𝓝 0)) →
  ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧ ∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → F q = f q

end PureShimura.N
