import Proofs.ArtinGalois.MatrixLinearNs832LinearRecurrenceNs94
import Proofs.ArtinGalois.SchemesCurvesNsCoreArithmeticNs1070

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 IsFinrankEqZeroPred ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 CoreArithmeticNs812 IsMultiplicativeSpectrumPoint AbelianHeightsNs314 CoreArithmeticNs1252 ArtinGaloisNs1938 ArtinGaloisNs2378 ZetaLSeriesNs44 ConvexMeasureNs58 IsValExistsPred CoprimeValStruct)

abbrev CoreArithmeticNs2402 := IntermediateField ℚ ℂ
def ConvexMeasureNs1308 (K : CoreArithmeticNs2402) (V : ValuationSubring ℂ) (p : ℕ) : Prop := ∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1
def PolynomialRingsNs402 (P : ∀ p, CoreArithmeticNs226 p → Prop) : Prop := IsPrimeValExistsPred4 fun p V => ∀ h, P p ⟨V, h⟩
def ComplexAnalyticNs6 (P : ∀ p, CoreArithmeticNs226 p → Prop) : Prop := ∃ K : CoreArithmeticNs2402, FiniteDimensional ℚ K ∧ PolynomialRingsNs402 fun p v => ConvexMeasureNs1308 K v.V p → P p v
variable {p : ℕ} (v : CoreArithmeticNs226 p) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n)
def CoreArithmeticNs3388 (M j : ℕ) (α β : CoreArithmeticNs1920 D.n ℚ) : Prop := Eqv p M α β ∧ MatrixLinearNs2764 v D j α β
def CoreArithmeticNs286 (q : ℕ) (δ : CoreArithmeticNs1920 D.n ℚ) (M j : ℕ) : Prop := ∀ σ u, IsCoeffExistsPred14 v.V q σ → C.SchemesCurvesNs244 σ c c u → CoreArithmeticNs3388 v M j δ (matrixMatrixDef_106 (u (M * p ^ j)))
def CoreArithmeticNs2062 : Prop := ∀ σ u (π : ℂ), IsCoeffExistsPred14 v.V 1 σ → C.SchemesCurvesNs244 σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
  ((coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.mvpoly_poly_coeff_ne_zero_lem c)) i j) < 1
abbrev SchemesCurvesNs588 (δ : CoreArithmeticNs1920 D.n ℚ) : Prop := WittSubspaceNs24 v 𝔱 3 (Complex.I • mvpoly_poly_eq_lem_10 c) δ
def IsCoprimeMemPred8 : Prop := (PolynomialRingsNs402 fun p v => ∀ M ∈ IsSumEqZeroPred4 D.n p, CoreArithmeticNs286 v C c 1 1 M 0) ∧
  ComplexAnalyticNs6 fun p v => ∀ M j : ℕ, M.Coprime p → CoreArithmeticNs286 v C c 1 1 M j ∧ ∀ δ, SchemesCurvesNs588 v c 𝔱 δ → CoreArithmeticNs286 v C c p δ M j
def CombinatoricsGraphNs544 : Prop := IsCoprimeMemPred8 C c 𝔱 ∧ ComplexAnalyticNs6 fun _ v => CoreArithmeticNs2062 v C c
def CoreArithmeticNs966 (h : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := h ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ∧
  ∀ (x : IsPolynomialRingsEqPred490 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k
def IsArtinGaloisExistsPred490 (D : PolynomialRingsNs280) (r M : ℕ) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := (∃ j, ArtinGaloisNs3002 D D (r ^ j) α) ∧ Eqv r M α 1
def IsMatrixMemPred4 (r M : ℕ) (U : MatrixLinearNs1520 D.n) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := IsArtinGaloisExistsPred490 D r M α ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ a ∈ D.cen U, α *ᵥ a = a
structure MatrixLinearNs1300 (U : MatrixLinearNs1520 D.n) (D₁ : PolynomialRingsNs280) (h_step_hyp_8978 : MatrixLinearNs1520 D₁.n) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ) (z : IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  one : One D₁ h_step_hyp_8978 ∧ ContainsSpecialLinear D c 𝔱 ∧ IsFinrankEqZeroPred c 𝔱 U
  mvpoly_poly_le_of_submodule_lem : Top.SchemesCurvesNs922 D₁ D (φ.map Int.cast) z ∧ Function.Injective φ.mulVec ∧ ∀ x, submoduleDef_248 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁
  pt : c = φ.map Int.cast *ᵥ D₁.y₀ + z ∧ D.submoduleAbsDef U c = (φ.map Int.cast *ᵥ · + z) '' D₁.X
  tor : h_step_hyp_8978.map (φ.map Int.cast).mulVecLin = U ⊓ 𝔱
variable {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644)
def IsMatrixLinearIffPred94 (M j : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ convex_measure_le_lem_54 v D M j, o.mat g = matrixMatrixDef_106 γ.1
def ConvexMeasureNs1594 (M : ℕ) (σ : ℂ ≃+* ℂ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (Ψ : T.R ≃+* T.R) : Prop := T.CoreArithmeticNs3736 σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧
  ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, o.mat g = matrixMatrixDef_106 γ.1 → g ∈ A) → ∀ x x' w,
    C.SchemesCurvesNs244 σ (o.pr x) (o.pr x') w → MatrixLinearNs774 (M * N) (w (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.CombinatoricsGraphNs820 σ Ψ A x (s • x')
def IsMatrixLinearExistsPred618 (A : Subgroup T.G) (O : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∀ x, m.ArtinGaloisNs1088 v.V x → o.pr x ∈ O → ∃ j, ∃ f ∈ m.B v.V A, T.PolynomialRingsNs64 j f ∧
  v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.ArtinGaloisNs1088 v.V x' → m.WittSubspaceNs42 AlgebraicNumbers x' → v.V.valuation (T.ev x' f) = 1 → o.pr x' ∈ O
def ArtinGaloisJoinNs (I : MatrixLinearNs1568 m) (U : MatrixLinearNs1520 D.n) : Set (Fin (T.n + 1) → ℂ) := insert (fun b => T.ev (o.sec c) (m.z (I b)))
  {ξ | ∃ w, D.ArtinGaloisNs2220 w ∧ w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.submoduleAbsDef U c) ∧ ξ = fun b => deriv (fun t => T.ev (o.sec (w t)) (m.z (I b))) 0}
def IsPolynomialRingsPropPred60 (P : ∀ (D : PolynomialRingsNs280) (_ : D.LinearRecurrenceNs6) (_ : ℕ) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → Prop) : Prop :=
  ∀ D C M T o m, 0 < M → 3 ∣ M → Is o 1 C M m → P D C M T o m
def PolynomialRingsNs712 (P : CoreArithmeticNs1920 D.n ℚ → Prop) (Δ : Subgroup T.G) : Prop := ∀ g, g ∈ Δ ↔ P (o.mat g)
def SchemesCurvesNs30 (M r : ℕ) : Prop := ComplexAnalyticNs6 fun _ v => ∀ Δ x, PolynomialRingsNs712 o (IsArtinGaloisExistsPred490 D r M) Δ → o.pr x = c → m.ArtinGaloisNs1088 v.V x → CoreArithmeticNs3878 m v.V Δ x
def IsValExistsPred48 : Prop := ComplexAnalyticNs6 fun p v => ∀ δ x I τ, SchemesCurvesNs588 v c 𝔱 (o.mat δ) → o.pr x = c → m.WittSubspaceNs42 AlgebraicNumbers x → IsMvpolyPolyPropPred34 m v.V x I τ → ∃ s Φ,
  CoreArithmeticNs3758 m v.V p s δ Φ x I τ ∧ ∀ w, ConvexMeasureNs1494 m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.PolynomialRingsNs64 j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → ArtinGaloisNs2186 m v.V w (m.Γ ⊓ val_lt_lem_128 δ m.Γ) y → m.ArtinGaloisNs1088 v.V (s • δ • y) ∧ PolynomialRingsNs1660 m v.V Φ (m.Γ ⊓ val_lt_lem_128 δ m.Γ) y

def IsFinrankNcardAbsLePred8 : Prop := ∀ D c 𝔱 m, ContainsSpecialLinear D c 𝔱 → 0 < m → ComplexAnalyticNs6 fun _ v => ∀ h, CoreArithmeticNs966 𝔱 h → ∃ δ, WittSubspaceNs24 v 𝔱 m h δ
def DynamicalSetting : Prop := ComplexAnalyticNs36 fun D _ _ M _ o m => ComplexAnalyticNs6 fun r _ => SchemesCurvesNs30 D.y₀ o m M r
def IsPrimeLePred38 : Prop := IsPolynomialRingsPropPred60 fun D C M _ o m => ∀ c 𝔱 r, ContainsSpecialLinear D c 𝔱 → CombinatoricsGraphNs544 C c 𝔱 → r.Prime → ¬ r ∣ M → SchemesCurvesNs30 c o m M r → IsValExistsPred48 c 𝔱 o m
def IsArtinGaloisEqPred1248 : Prop := IsPolynomialRingsPropPred60 fun _ C M T o m => ∀ σ y y' u Ψ g g', C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → ConvexMeasureNs1594 C o m M σ u Ψ →
  CoreArithmeticNs2200 u u (o.mat g) (o.mat g') → ∀ i, Ψ (T.ρ g⁻¹ (m.z i)) = T.ρ g'⁻¹ (m.z i)
def IsMvpolyPolyValIffPred2 : Prop := IsPolynomialRingsPropPred60 fun D C M T o m => (∀ y, D.CombinatoricsGraphNs366 y → ∃ x, o.pr x = y ∧ m.WittSubspaceNs42 AlgebraicNumbers x) ∧ PolynomialRingsNs402 fun p v => ArtinGaloisNs636 m v.V p ∧
  (∀ x, IsArtinGaloisExistsPred334 v C (o.pr x) ↔ ∃ t : ℂˣ, m.ArtinGaloisNs1088 v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → IsMatrixLinearExistsPred618 v o m m.Γ {y | CoreArithmeticNs1252 v C h y}) ∧
  (M = 3 → (∀ y y', IsMultiplicativeSpectrumPoint v C 3 0 y y' ↔ ∃ i, CoreArithmeticNs812 v C i y ∧ CoreArithmeticNs812 v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.PolynomialRingsNs64 j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.ArtinGaloisNs1088 v.V x → (CoreArithmeticNs1252 v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) j A → m.SchemesCurvesNs856 v.V A → ArtinGaloisNs2378 v C (M * N) j ∧
    (∀ x x', IsMultiplicativeSpectrumPoint v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.MatrixLinearNs774 v.V A (t • x) (t' • x')) ∧
    ∀ i f, AbelianHeightsNs314 v C (3 * N) i f → IsMatrixLinearExistsPred618 v o m A {y | CoreArithmeticNs812 v C i y ∧ v.V.valuation (f y) = 1}

def CombinatoricsGraphNs520 : Prop := (∀ K : CoreArithmeticNs2402, FiniteDimensional ℚ K → PolynomialRingsNs402 fun p v => ∀ σ, IsCoeffExistsPred14 v.V 1 σ ∨ (ConvexMeasureNs1308 K v.V p ∧ IsCoeffExistsPred14 v.V p σ) → ∀ a ∈ K, σ a = a) ∧
  ∀ P, ComplexAnalyticNs6 P → ∀ N, 0 < N → ∃ (r : ℕ) (w : CoreArithmeticNs226 r), r.Prime ∧ ¬ r ∣ N ∧ P r w
def CombinatoricsGraphNs560 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) c M, D.CombinatoricsGraphNs366 c → 0 < M → 3 ∣ M → ∃ K : CoreArithmeticNs2402, FiniteDimensional ℚ K ∧ ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ K, σ a = a) → σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.SchemesCurvesNs244 σ c c u) ∧ ∀ u, C.SchemesCurvesNs244 σ c c u → MatrixLinearNs774 M (u M) 1
def matrixMatrixDef_282 : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → D.CombinatoricsGraphNs366 c ∧ {U | IsFinrankEqZeroPred c 𝔱 U}.Finite ∧ ∃ e : Module.Basis (Fin D.n) ℂ (IsPolynomialRingsEqPred490 D.n ℂ),
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ ∀ i, (∀ h ∈ core_arithmetic_le_lem 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : CoreArithmeticNs1920 D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ core_arithmetic_le_lem 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def IsPrimeNePred12 : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → CoreArithmeticNs966 𝔱 (Complex.I • mvpoly_poly_eq_lem_10 c) ∧ ∀ p (v : CoreArithmeticNs226 p) m h h' δ δ', p.Prime → p ≠ 3 → CoreArithmeticNs966 𝔱 h → CoreArithmeticNs966 𝔱 h' →
  WittSubspaceNs24 v 𝔱 m h δ → WittSubspaceNs24 v 𝔱 m h' δ' → WittSubspaceNs24 v 𝔱 m (h + h') (δ * δ') ∧ (3 ∣ m → h = h' → δ = δ')
def IsMatrixLinearLtPred68 : Prop := ∀ (D : PolynomialRingsNs280) d α (Λ : Set (matrixLinearDef_768 D.n)), ArtinGaloisNs3002 D D d α → Λ ⊆ D.core_arithmetic_eq_of_matrix_lem_476 3 → (∀ a, (∀ y ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D y a) → α *ᵥ a = a) →
  (∀ y ∈ D.X, ∃ γ ∈ Λ, mvpoly_poly_eq_lem_4 α y = arithmeticAction γ y) → ∃ γ ∈ Λ, α = matrixMatrixDef_106 γ.1
def IsCoprimeExistsPred16 : Prop := IsPolynomialRingsPropPred60 fun D _ M T o m => (∀ r N U, ∃ Δ Δ', PolynomialRingsNs712 o (IsArtinGaloisExistsPred490 D r N) Δ ∧ PolynomialRingsNs712 o (IsMatrixMemPred4 r N U) Δ') ∧ (PolynomialRingsNs402 fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, IsMatrixLinearIffPred94 v o (M * N) j A ∧ ConvexMeasureSitesNs m A ∧ (j = 0 → N ∈ IsSumEqZeroPred4 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → ArtinGaloisNs3002 D D d (o.mat η) → IsMatrixLinearIffPred94 v o (M * N * d ^ 2) j A' → A' ≤ val_lt_lem_128 η A) ∧
  ∀ c 𝔱, ContainsSpecialLinear D c 𝔱 → PolynomialRingsNs402 fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) j A → SchemesCurvesNs588 v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.polynomial_rings_exists_lem A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def IsCoprimeIffPred : Prop := IsPolynomialRingsPropPred60 fun _ C M T o m => PolynomialRingsNs402 fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → ConvexMeasureNs1594 C o m M σ u Ψ →
  N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) j A → (∀ f, Ψ f ∈ T.polynomial_rings_exists_lem A ↔ f ∈ T.polynomial_rings_exists_lem A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.polynomial_rings_exists_lem A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → CoreArithmeticNs3388 v N j (matrixMatrixDef_106 (u (N * p ^ j)) * o.mat d) (o.mat d' * matrixMatrixDef_106 (u (N * p ^ j)))
def CoreArithmeticNs3204 (M e N j : ℕ) (δ : CoreArithmeticNs1920 D.n ℚ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) : Prop := ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ d d' : matrixLinearDef_768 D.n, d⁻¹ * γ ^ e ∈ convex_measure_le_lem_54 v D N j ∧
  submoduleDef_162 d' * δ = δ * submoduleDef_162 d ∧ CoreArithmeticNs3388 v N j (matrixMatrixDef_106 (u (N * p ^ j)) * submoduleDef_162 d) (submoduleDef_162 d' * matrixMatrixDef_106 (u (N * p ^ j)))
def IsPrimeExistsPred160 : Prop := ∀ (D : PolynomialRingsNs280) M e, 0 < M → 3 ∣ M → 0 < e → D.CoreArithmeticNs236 ⊤ D.y₀ → ∃ N₀, 0 < N₀ ∧ ∀ p (v : CoreArithmeticNs226 p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → ArtinGaloisNs3002 D D (p ^ i) δ → Eqv p 3 δ 1 → p ≠ 3 → MatrixLinearNs806.CoreArithmeticNs2910 D u u' → (∀ z : CoreArithmeticNs1920 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → MatrixLinearNs774 N (u N * z) (z * u N)) → (∀ N, 0 < N → CoreArithmeticNs3204 v M e (N * N₁) 0 δ u → Eqv p N δ (matrixMatrixDef_106 (u N))) ∧
    ((∀ j, CoreArithmeticNs3204 v M e 1 j δ u) → ∀ j, MatrixLinearNs2764 v D j δ (matrixMatrixDef_106 (u (p ^ j))))
def IsCoprimeExistsPred6 : Prop := ∀ D 𝔱, One D 𝔱 → ComplexAnalyticNs6 fun p _ => ∀ u u' j, MatrixLinearNs806.CoreArithmeticNs2910 D u u' → (∀ a ∈ 𝔱, MatrixLinearNs806.PolynomialRingsNs1332 u a a) → ∃ (d : ℕ) (θ : CoreArithmeticNs1920 D.n ℚ) (B : CoreArithmeticNs1920 D.n ℤ),
  d.Coprime p ∧ ArtinGaloisNs3002 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - matrixMatrixDef_106 (u (p ^ j))) = (p ^ j : ℚ) • matrixMatrixDef_106 B
def IsMatrixLinearExistsPred206 : Prop := ∀ D c 𝔱 U, ContainsSpecialLinear D c 𝔱 → IsFinrankEqZeroPred c 𝔱 U → ∃ D₁ h_step_hyp_8978 φ z, MatrixLinearNs1300 c 𝔱 U D₁ h_step_hyp_8978 φ z
def IsValExistsPred12 : Prop := ∀ (K : CoreArithmeticNs2402) (N : ℕ), FiniteDimensional ℚ K → 0 < N → ∃ L : CoreArithmeticNs2402, FiniteDimensional ℚ L ∧ ∀ b : ℂ, b ^ 2 ∈ K →
  (∀ O : ValuationSubring ℂ, O.valuation N = 1 → ∃ a ∈ K, O.valuation b = O.valuation a) → b ∈ L
def IsLogHeightFinrankExistsPred4 : Prop := ∀ D c 𝔱 U D₁ h_step_hyp_8978 φ z r, MatrixLinearNs1300 (D := D) c 𝔱 U D₁ h_step_hyp_8978 φ z → r.Prime → r ≠ 3 → ∃ (L : CoreArithmeticNs2402) (d : ℕ), FiniteDimensional ℚ L ∧
  0 < d ∧ ∀ α₁, IsArtinGaloisExistsPred490 D₁ r 3 α₁ → ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' core_arithmetic_le_lem U), (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) ∧ g.det ≠ 0 ∧
    (∀ a ∈ core_arithmetic_le_lem (D.cen U), g *ᵥ a = a) ∧ g * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) * coeff_deg_sum_mem_lem α₁ ∧
    ∀ i j, g i j ∈ L ∧ ∃ k : ℕ, IsIntegral ℤ (r ^ k * d * g i j) ∧ IsIntegral ℤ (r ^ k * d * g⁻¹ i j)
def IsMatrixExistsPred210 : Prop := ∀ D c 𝔱 U D₁ h_step_hyp_8978 φ z r M, MatrixLinearNs1300 (D := D) c 𝔱 U D₁ h_step_hyp_8978 φ z → r.Prime → r ≠ 3 → 0 < M → ∃ S : Set (CoreArithmeticNs1920 D₁.n ℚ), S.Finite ∧
  ∀ α₁, IsArtinGaloisExistsPred490 D₁ r 3 α₁ → ∃ t ∈ S, IsArtinGaloisExistsPred490 D₁ r 3 t ∧ ∃ α, IsMatrixMemPred4 r M U α ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * α₁

def IsMatrixLinearEqPred1168 : Prop := ∀ D (C : D.LinearRecurrenceNs6) 𝔱, One D 𝔱 → IsCoprimeMemPred8 C D.y₀ 𝔱
def IsArtinGaloisEqPred666 : Prop := MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.IsMatrixLinearLtPred → IsMatrixExistsPred248 → ConvexMeasureNs1604.IsIdealExistsPred12 → IsFinrankEqPred26 → AbsStruct34 → IsPolySeparableInjExistsPred → PolynomialRingsNs1868 → IsArtinGaloisExistsPred280 → CoreArithmeticNs1730 → IsMatrixLinearEqPred140 → IsFinrankNcardAbsLePred8 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsPrimeNePred12 →
  IsCoprimeExistsPred16 → IsCoprimeIffPred → IsPrimeExistsPred160 → IsMatrixLinearEqPred1168
def IsMatrixLinearEqPred2014 : Prop := ∀ D (C : D.LinearRecurrenceNs6) 𝔱, One D 𝔱 → ComplexAnalyticNs6 fun _ v => CoreArithmeticNs2062 v C D.y₀
def IsArtinGaloisEqPred192 : Prop := F.CanonicalHeights → MatrixLinearNs806.MatrixLinearNs14 → IsZetaLseriesExistsPred2 → IsMatrixLinearEqPred1402 → IsMatrixExistsPred248 → ConvexMeasureNs1604.IsPolynomialRingsIffPred40 → IsFinrankEqPred26 → AbsStruct34 → IsPolySeparableInjExistsPred → IsMatrixLinearExistsPred460 → PolynomialRingsNs1868 → IsCoeffLePred20 → IsIdealExistsPred8 → IsArtinGaloisExistsPred280 → CoreArithmeticNs1730 → IsSumExistsPred130 → IsPrimeValLtPred4 →
  IsValExistsPred60 → IsFinrankNcardAbsLePred8 → IsArtinGaloisEqPred1248 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsPrimeNePred12 → IsCoprimeExistsPred16 → IsCoprimeExistsPred6 → IsMatrixLinearEqPred1168 → IsMatrixLinearEqPred2014
def MeasurableAbsStruct : Prop := ∀ D (C : D.LinearRecurrenceNs6) c 𝔱, Nonempty WittSubspaceNs1120 → ContainsSpecialLinear D c 𝔱 → CombinatoricsGraphNs544 C c 𝔱
def IsArtinGaloisEqPred1008 : Prop := CoreArithmeticNs3762.IsArtinGaloisEqPred138 → F.MatrixLinearNs992 → MatrixLinearNs806.IsMatrixLinearEqPred1664 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsPrimeNePred12 → IsMatrixLinearExistsPred206 → IsMatrixLinearEqPred1168 → IsMatrixLinearEqPred2014 → MeasurableAbsStruct

def IsPolyIffPred4 : Prop := IsPolynomialRingsPropPred60 fun D _ _ _ o m => ∃ (T' : CombinatoricsGraphNs618) (m' : T'.MatrixLinearNs1644) (e : Ext m m'), T'.IsCompactAbsExistsPred2 ∧ ∀ (j : ℕ) (F : T'.X → ℂ), MatrixLinearNs2814 j F →
  ((∃ f, ∀ y, T'.ev y f = F y) ↔ D.ComplexAnalyticNs154 (fun y => F (e.x.symm (o.sec y))) ∧ ∃ P : Polynomial T'.R, P.Monic ∧
    ∀ y, P.eval₂ (T'.ev y : T'.R →+* ℂ) (F y) = 0)
def IsMatrixLinearExistsPred172 : Prop := IsPolynomialRingsPropPred60 fun D _ _ T o _ => IsPolynomialRingsPropPred60 fun D₁ _ _ _ o₁ m₁ => ∀ α z, Top.SchemesCurvesNs922 D₁ D α z → ∃ (T' : CombinatoricsGraphNs618) (m' : T'.MatrixLinearNs1644) (e : Ext m₁ m')
  (L : MatrixLinearNs2280 T T'), T'.IsCompactAbsExistsPred2 ∧ (∀ y, o.pr (L.l y) = submoduleMatrixMatrixDef_2 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.PolynomialRingsNs64 j f → D₁.ComplexAnalyticNs154 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def IsSubmoduleNeZeroPred2 : Prop := IsPolynomialRingsPropPred60 fun D _ _ T o m => ∀ c 𝔱, ContainsSpecialLinear D c 𝔱 → ∀ a ∈ m.χ, ∀ I, T.ev (o.sec c) (complexAnalyticDef_2 m a I) ≠ 0 →
  Submodule.span ℂ (⋃ U, ⋃ _ : IsFinrankEqZeroPred c 𝔱 U, ArtinGaloisJoinNs c o m I U) = ⊤
def IsCoprimeMemPred6 : Prop := IsPolynomialRingsPropPred60 fun D C M _ o m => PolynomialRingsNs402 fun p v => (∀ d α y, ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred334 v C y → IsArtinGaloisExistsPred334 v C (mvpoly_poly_eq_lem_4 α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ IsSumEqZeroPred4 D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) 0 A → m.SchemesCurvesNs856 v.V A) → ∀ η, ArtinGaloisNs3002 D D d (o.mat η) → CoreArithmeticNs2718 m v.V (.zpowers η)
def IsSubmoduleExistsPred92 (M r : ℕ) (U : MatrixLinearNs1520 D.n) : Prop := ∀ x, o.pr x = c → m.WittSubspaceNs42 AlgebraicNumbers x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ b, ξ b ∈ AlgebraicNumbers) ∧ ArtinGaloisJoinNs c o m I U ⊆ Submodule.span ℂ W ∧ ComplexAnalyticNs6 fun _ v => (∀ y ∈ D.submoduleAbsDef U c, IsArtinGaloisExistsPred334 v C y) ∧
    ∀ Δ j j', PolynomialRingsNs712 o (IsMatrixMemPred4 r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 j' f' →
      (∀ y I τ, IsMvpolyPolyPropPred34 m v.V y I τ → PolynomialRingsNs1006 v.V (τ f) ∧ PolynomialRingsNs1006 v.V (τ f')) → PolynomialRingsNs2168 v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.ArtinGaloisNs1088 v.V y → o.pr y ∈ D.submoduleAbsDef U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, IsMvpolyPolyPropPred34 m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
def IsMatrixLinearEqPred320 (P : ∀ (D : PolynomialRingsNs280) (_ : D.LinearRecurrenceNs6) (_ : IsPolynomialRingsEqPred490 D.n ℝ) (_ : MatrixLinearNs1520 D.n) (_ : ℕ) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → Prop) : Prop :=
  ∀ S : WittSubspaceNs1120, CoreArithmeticNs3762.IsPrimeExistsPred136 S → ∀ D c 𝔱 M T o m, ContainsSpecialLinear D c 𝔱 → 0 < M → 3 ∣ M → Is o 1 (S.C D) M m → P D (S.C D) c 𝔱 M T o m
def IsMatrixLinearEqPred400 : Prop := IsMatrixLinearEqPred320 fun _ C c 𝔱 M _ o m => ComplexAnalyticNs6 fun r _ => ∀ U, IsFinrankEqZeroPred c 𝔱 U → IsSubmoduleExistsPred92 C c o m M r U
def IsArtinGaloisEqPred426 : Prop := IsMatrixExistsPred248 → ConvexMeasureNs1604.IsMatrixLinearEqPred664 → ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 → IsFinrankEqPred26 → IsArtinGaloisEqPred1428 → IsMatrixLinearEqPred912 → AbsStruct34 → IsPolySeparableInjExistsPred → IsExpMonoSuppEventuallyPred → IsCoeffLePred20 → IsArtinGaloisExistsPred192 → IsValNeZeroPred4 → IsMvpolyPolyExistsPred266 → IsArtinGaloisIffPred132 → DynamicalSetting → IsMvpolyPolyValIffPred2 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsMatrixLinearExistsPred206 →
  IsMatrixExistsPred210 → IsMatrixLinearExistsPred172 → IsCoprimeMemPred6 → IsMatrixLinearEqPred400
def IsMatrixLinearEqPred458 : Prop := IsMatrixLinearEqPred320 fun _ _ c _ M _ o m => ComplexAnalyticNs6 fun r _ => SchemesCurvesNs30 c o m M r
def IsArtinGaloisEqPred1436 : Prop := ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 → IsFinrankEqPred26 → IsMatrixLinearEqPred912 → AbsStruct34 → IsCoeffValLtPred → IsMvpolyPolyValIffPred2 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsSubmoduleNeZeroPred2 → IsCoprimeMemPred6 → IsMatrixLinearEqPred400 → IsMatrixLinearEqPred458
def IsCoprimeEqPred : Prop := IsMatrixLinearEqPred320 fun _ _ _ _ M _ o m => ComplexAnalyticNs6 fun p v => ∀ (N : ℕ) j A, N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) j A → m.SchemesCurvesNs856 v.V A
def IsArtinGaloisEqPred456 : Prop := ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 → AbsStruct34 → CoreArithmeticNs1730 → IsFinrankNcardAbsLePred8 → IsPrimeLePred38 → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 → matrixMatrixDef_282 → IsPrimeNePred12 → IsCoprimeExistsPred16 → MeasurableAbsStruct → IsMatrixLinearEqPred458 → IsCoprimeEqPred

def IsArtinGaloisEqPred1196 (P : ∀ (D : PolynomialRingsNs280), D.LinearRecurrenceNs6 → IsPolynomialRingsEqPred490 D.n ℝ → MatrixLinearNs1520 D.n → Prop) : Prop := ∀ S : WittSubspaceNs1120, CoreArithmeticNs3762.IsPrimeExistsPred136 S → ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → P D (S.C D) c 𝔱
def AnalyticSubmoduleStruct : Prop := IsArtinGaloisEqPred1196 fun D C c 𝔱 => ∀ m, 0 < m → ComplexAnalyticNs6 fun r _ => ComplexAnalyticNs6 fun p v => (ConvexMeasureNs58 v C r (3 * m) c ⊤ ∧ ∀ U, IsFinrankEqZeroPred c 𝔱 U →
  ConvexMeasureNs58 v C r (3 * m) c U ∧ ∀ y ∈ D.submoduleAbsDef U c, IsArtinGaloisExistsPred334 v C y) ∧ ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ IsFinrankEqZeroPred c 𝔱 U → IsValExistsPred v C r (3 * m) (3 * M) c U
def IsConvexMeasureEqPred192 : Prop := IsMatrixExistsPred248 → ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 → IsIdealExistsPred8 → IsSumIffPred6 → IsValNeZeroPred4 → IsMvpolyPolyValIffPred2 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsCoprimeMemPred6 → IsMatrixLinearEqPred400 → IsMatrixLinearEqPred458 → IsCoprimeEqPred → AnalyticSubmoduleStruct
def IsCoprimeMemPred2 : Prop := IsArtinGaloisEqPred1196 fun D C _ _ => (PolynomialRingsNs402 fun p v => ∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v C M 0) ∧ ComplexAnalyticNs6 fun p v => ∀ M j : ℕ, M.Coprime p →
  ArtinGaloisNs2378 v C (3 * M) j ∧ ArtinGaloisNs1938 v C M j ∧ ∀ d : ℕ, d.Coprime p → ZetaLSeriesNs44 v C C (3 * M) j d
def IsArtinGaloisEqPred2016 : Prop := MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.IsMatrixLinearLtPred → IsMatrixExistsPred248 → ConvexMeasureNs1604.IsIdealExistsPred12 → ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 → IsFinrankEqPred26 → AbsStruct34 → IsSumIffPred6 → IsArtinGaloisExistsPred192 → IsArtinGaloisExistsPred36 → IsMatrixDetExistsPred54 → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsCoprimeIffPred → MeasurableAbsStruct →
  IsCoprimeMemPred6 → IsCoprimeEqPred → IsCoprimeMemPred2
def IsMatrixLinearExistsPred612 : Prop := IsMatrixLinearEqPred320 fun _ C c 𝔱 M T o m => M = 3 → ComplexAnalyticNs6 fun p v => ∀ s δ Φ x I τ w y, SchemesCurvesNs588 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → CoreArithmeticNs3758 m v.V p s δ Φ x I τ → ConvexMeasureNs1494 m v.V τ w → m.ArtinGaloisNs1088 v.V y → (∀ γ ∈ m.Γ, ArtinGaloisNs2186 m v.V w (m.Γ ⊓ val_lt_lem_128 δ m.Γ) (γ • y) →
    m.ArtinGaloisNs1088 v.V (s • δ • γ • y) ∧ PolynomialRingsNs1660 m v.V Φ (m.Γ ⊓ val_lt_lem_128 δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, ArtinGaloisNs2186 m v.V w (m.Γ ⊓ val_lt_lem_128 δ m.Γ) (γ • y) ∧
      CoreArithmeticNs3762.MatrixLinearNs718 v C (o.mat (δ * γ)) (o.pr y)
def IsArtinGaloisEqPred740 : Prop := MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.IsMatrixLinearLtPred → IsFinrankEqPred26 → IsMatrixLinearEqPred912 → AbsStruct34 → IsSumIffPred6 → IsArtinGaloisExistsPred36 → IsMatrixDetExistsPred54 → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsCoprimeExistsPred16 → IsCoprimeIffPred → MeasurableAbsStruct → IsCoprimeEqPred → IsMatrixLinearExistsPred612
def IsAbsMemPred40 : Prop := IsArtinGaloisEqPred1196 fun D C c 𝔱 => ∀ m, 0 < m → (PolynomialRingsNs402 fun p v => ∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v C M 0) ∧
  ComplexAnalyticNs6 fun r _ => ComplexAnalyticNs6 fun _ v => ∃ δ, CoprimeValStruct v C r (3 * m) c 𝔱 δ
def IsMatrixLinearEqPred868 : Prop := MatrixLinearNs806.MatrixLinearNs14 → IsMatrixExistsPred248 → ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 → IsFinrankEqPred26 → IsMatrixLinearEqPred912 → AbsStruct34 → IsArtinGaloisExistsPred192 → IsFinrankNcardAbsLePred8 → IsPrimeLePred38 → IsMvpolyPolyValIffPred2 → CombinatoricsGraphNs520 → CombinatoricsGraphNs560 → matrixMatrixDef_282 → IsPrimeNePred12 → MeasurableAbsStruct → IsMatrixLinearEqPred458 → AnalyticSubmoduleStruct → IsCoprimeMemPred2 → IsMatrixLinearExistsPred612 → IsAbsMemPred40
def IsArtinGaloisEqPred552 : Prop := CoreArithmeticNs3762.IsArtinGaloisEqPred138 → F.MatrixLinearNs992 → MatrixLinearNs806.IsMatrixLinearEqPred1664 → IsMatrixExistsPred248 → ConvexMeasureNs1604.IsMatrixLinearEqPred664 → IsMvpolyPolyExistsPred266 → IsMatrixLinearIffPred126 → IsArtinGaloisIffPred132 → IsMvpolyPolyValIffPred2 → IsMatrixLinearExistsPred172 → IsCoprimeMemPred2 → ∀ S, CoreArithmeticNs3762.IsPrimeExistsPred136 S → CoreArithmeticNs3762.IsPolyValExistsPred2 S

end PureShimura.MatrixLinearNs832
