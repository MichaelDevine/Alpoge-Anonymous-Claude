import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
import Proofs.MatrixLinear.WAbsExists
import Proofs.MatrixLinear.EAlgClosureLoc10
import Proofs.MatrixLinear.GTau2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Filter Topology RealInnerProductSpace

structure CoreArithmeticNs42 (G : Type) [Group G] where
  H : Type
  [nm : NormedAddCommGroup H]
  [tensorLiouvilleDef_126 : InnerProductSpace ℝ H]
  [cp : CompleteSpace H]
  π : G →* (H ≃ₗᵢ[ℝ] H)
attribute [instance] CoreArithmeticNs42.nm CoreArithmeticNs42.tensorLiouvilleDef_126 CoreArithmeticNs42.cp
def CoreArithmeticNs42.ConvexMeasureConeNs2 {G : Type} [Group G] (R : CoreArithmeticNs42 G) (A : Set G) (v : R.H) : Prop := ∀ g ∈ A, R.π g v = v
def IsPolynomialRingsEqPred1216 (P : ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [MeasurableSpace 𝒢], Measure 𝒢 → Subgroup 𝒢 → Prop) : Prop :=
  ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [T2Space 𝒢] [LocallyCompactSpace 𝒢]
    [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (ν : Measure 𝒢) [ν.IsHaarMeasure] (Γ : Subgroup 𝒢)
    [DiscreteTopology Γ], P 𝒢 ν Γ
def IsMeasurableNcardAbsExistsPred : Prop := IsPolynomialRingsEqPred1216 fun 𝒢 _ _ _ ν Γ => ∃ F, IsFundamentalDomain Γ F ν ∧ ∀ (B B' : ℕ → Set 𝒢) (m : ℕ → ℕ),
  (∀ i, MeasurableSet (B' i)) → (∀ g, ∃ γ ∈ Γ, ∃ i, 0 < m i ∧ γ * g ∈ B i) → (∀ i, ∀ g ∈ B i, m i ≤ {γ ∈ Γ | γ * g ∈ B' i}.encard) →
    ν F ≤ ∑' i, ν (B' i) / m i
def IsPolynomialRingsEqPred18 : Prop := IsPolynomialRingsEqPred1216 fun 𝒢 _ _ _ ν Γ => ∀ (Δ : Subgroup 𝒢) (Λ : ℕ → Subgroup 𝒢) F (κ : 𝒢 → ℝ), Γ ≤ Δ → Λ 0 = Γ → Antitone Λ →
  (∀ j, (Λ j).relIndex Γ ≠ 0 ∧ ∀ α ∈ Δ, ∃ i, ∀ γ ∈ Λ i, α⁻¹ * γ * α ∈ Λ j) → IsFundamentalDomain Γ F ν → ν F < ⊤ → Continuous κ →
  HasCompactSupport κ → (∀ g, 0 ≤ κ g ∧ κ g ≤ 1) → ∃ (R : CoreArithmeticNs42 Δ) (k : 𝒢 → R.H) (e : R.H),
    Dense {v | ∃ j, R.ConvexMeasureConeNs2 {α | α.1 ∈ Λ j} v} ∧ R.ConvexMeasureConeNs2 Set.univ e ∧ ‖e‖ = 1 ∧ ∀ g, R.ConvexMeasureConeNs2 {α | α.1 ∈ Γ} (k g) ∧
      ⟪k g, e⟫ * ν.real F = ∫ x, κ x ∂ν ∧ ((∀ γ ∈ Γ, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1) → ‖k g‖ ^ 2 ≤ ⟪k g, e⟫) ∧
      ∀ g', (∀ α, ⟪R.π α (k g), k g'⟫ ≠ 0 → ∃ γ ∈ Γ, ∃ γ' ∈ Γ, ∃ x, κ x ≠ 0 ∧ κ (g'⁻¹ * (γ' * α * γ) * g * x) ≠ 0) ∧
        ∀ v j, R.ConvexMeasureConeNs2 {α | α.1 ∈ Λ j} v → Dense (Subtype.val '' {α | R.π α v = v}) → ⟪v, k g⟫ = ⟪v, k g'⟫
def IsAbsEventuallyPred4 : Prop := ∀ (Δ G : Type) [Group Δ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : Δ →* G) (R : CoreArithmeticNs42 Δ),
  DenseRange p → Dense {v | ∃ O ∈ 𝓝 (1 : G), R.ConvexMeasureConeNs2 (p ⁻¹' O) v} → ∃ π : G →* (R.H ≃ₗᵢ[ℝ] R.H), (∀ α, π (p α) = R.π α) ∧
    ∀ v, Continuous (π · v) ∧ ∀ O, IsOpen O → R.ConvexMeasureConeNs2 (p ⁻¹' O) v → ∀ g ∈ O, π g v = v
def IsArtinGaloisExistsPred130 : Prop := ∀ (G : Type) [Group G] (R : CoreArithmeticNs42 G) (x z : Fin 3 → G) (r j : ℕ) (u v u₀ : R.H), r.Prime → 16 ≤ r →
  (∀ i, x i * x (i + 1) = x (i + 1) * x i * z i ∧ Commute (z i) (x i) ∧ Commute (z i) (x (i + 1)) ∧
    Dense {w | ∃ m, R.π (z i ^ r ^ m) w = w}) → R.ConvexMeasureConeNs2 (Set.range x) u₀ → (∀ w, R.ConvexMeasureConeNs2 (Set.range x) w → ⟪u - u₀, w⟫ = 0) →
  ‖u‖ * ‖v‖ < 2 ^ j * |⟪u₀, v⟫| → ∃ s : List (G × G), s.length = j + 1 ∧
    (∀ p ∈ s, p.1 ∈ Subgroup.zpowers (x 2) ∧ p.2 ∈ Subgroup.closure {x 0, x 1}) ∧ ⟪R.π (s.map fun p => p.1 * p.2).prod u, v⟫ ≠ 0
def PolynomialRingsNs1888 : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ) [Fact r.Prime],
  (∀ (x : Fin 3 → Fin 3 → ℚ_[r] → G) (S : Subgroup G), IsClosed (S : Set G) → (∀ i j, i ≠ j → Continuous (x i j) ∧ ∀ a b,
    x i j (a + b) = x i j a * x i j b ∧ ∀ k, k ≠ i → k ≠ j → x i j a * x j k b * (x i j a)⁻¹ * (x j k b)⁻¹ = x i k (a * b)) → x 0 1 1 ∈ S → x 1 2 1 ∈ S →
    x 2 0 (r : ℚ_[r])⁻¹ ∈ S → ∀ i j a, i ≠ j → x i j a ∈ S) ∧ ∀ (R : CoreArithmeticNs42 G) v a g, Continuous (R.π · v) → R.π a v = v →
      Tendsto (fun m : ℕ => a ^ m * g * (a ^ m)⁻¹) atTop (𝓝 1) → R.π g v = v
def ConvexMeasureStruct90 : Prop := ∀ (K : Type) [Field K] [CharZero K] n (E F H : CoreArithmeticNs1920 n K), IsNilpotent E → IsNilpotent F → E * F - F * E = H →
  let x := fun A : CoreArithmeticNs1920 n K => IsNilpotent.exp A
  (Commute H E → Commute H F → IsNilpotent H ∧ x E * x F = x F * x E * x H) ∧ (H * E - E * H = (2 : K) • E →
    H * F - F * H = -((2 : K) • F) → ⨆ m : ℤ, Module.End.eigenspace H.mulVecLin m = ⊤ ∧ ∀ (t : K) (m : ℤ) v, t ≠ 0 →
      H *ᵥ v = (m : K) • v → (x (t • E) * x (-t⁻¹ • F) * x (t • E) * (x (-E) * x F * x (-E))) *ᵥ v = t ^ m • v)
section
variable (D : PolynomialRingsNs280) {r : ℕ} [Fact r.Prime]
def tot_deg_exists_of_mvpoly_poly_lem_8 (Z : IsPolynomialRingsEqPred490 D.n ℚ_[r]) : CoreArithmeticNs1920 D.n ℚ_[r] := IsNilpotent.exp (ad D.L ℚ_[r] Z)
structure MatrixLinearNs2454 (Z : Fin 3 → Fin 3 → IsPolynomialRingsEqPred490 D.n ℚ_[r]) (a : IsPolynomialRingsEqPred490 D.n ℚ_[r]) : Prop where
  rel : ∀ i j, i ≠ j → ad D.L _ (Z i j) ^ 3 = 0 ∧ ad D.L _ (Z i j) ^ 2 *ᵥ Z j i = -((2 : ℚ_[r]) • Z i j) ∧ ∀ k, k ≠ i → k ≠ j →
    ad D.L _ (Z i j) *ᵥ Z j k = Z i k ∧ ad D.L _ (Z i j) *ᵥ Z i k = 0 ∧ ad D.L _ (Z i j) *ᵥ Z k j = 0
  all : ∀ W : Submodule ℚ_[r] (IsPolynomialRingsEqPred490 D.n ℚ_[r]), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤
  matrix_linear_le_lem_378 : (minpoly ℚ_[r] (ad D.L _ a)).Separable ∧ ad D.L _ a *ᵥ ad D.L _ (Z 0 1) *ᵥ Z 1 0 = 0 ∧
    ∀ b b', ad D.L _ a *ᵥ b = 0 → ad D.L _ a *ᵥ b' = 0 → ad D.L _ b *ᵥ b' = 0
end
def IsPrimeExistsPred224 : Prop := ∀ D₀, IsPolynomialRingsNeZeroPred D₀ → ArtinGaloisNs1596 D₀ → ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∀ n, ∃ c : ℕ, ∀ D ι X, IsPolynomialRingsNeZeroPred D → D.n ≤ n →
  IsMatrixPrimeNormExistsPred4 D₀ D ι X X → ∃ Z a, MatrixLinearNs2454 D (r := r) Z a ∧ ∀ g ∈ Algebra.adjoin ℤ_[r] (Set.range fun p : Fin 3 × Fin 3 => ad D.L ℚ_[r] (Z p.1 p.2)),
    ∀ i j, ‖g i j‖ ≤ (X + 2) ^ c
def PolynomialRingsStruct452 : Prop := ∀ (D : PolynomialRingsNs280) (r : ℕ) [Fact r.Prime] (S : Submonoid (CoreArithmeticNs1920 D.n ℚ_[r])) (N : Set (IsPolynomialRingsEqPred490 D.n ℚ_[r])),
  (∀ Z ∈ N, IsNilpotent (ad D.L _ Z) ∧ ∀ t : ℚ_[r], tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z) ∈ S) → (∀ W, Lie.Sub D.L W → (∀ Z ∈ N, Z ∈ W) → W = ⊤) →
    ∃ ε > 0, ∀ g, Lie.MatrixLinearNs34 D.L g → E.ArtinGaloisNs2082 ε g 1 → g ∈ closure (S : Set (CoreArithmeticNs1920 D.n ℚ_[r]))
def AnalyticSubmoduleStruct : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) (τ : CoreArithmeticNs1920 D.n ℚ), IsPolynomialRingsNeZeroPred D → 0 < M → D.MatrixLinearNs62 D τ → (∃ x ∈ D.X, coreArithmeticDef_224 τ x = x) → ¬ IsOfFinOrder τ →
  CoreArithmeticNs4008 D ⊆ closure (artin_galois_iff_lem_86 '' Submonoid.closure (insert τ (matrixMatrixDef_106 '' D.core_arithmetic_eq_of_matrix_lem_476 M)))
def IsConvexMeasureEqPred192 : Prop := IsPolynomialRingsIffPred → MatrixLinearNs1452.IsSubmoduleEqZeroPred8 → AnalyticSubmoduleStruct
def IsConvexMeasureEqPred150 : Prop := ∀ (D : PolynomialRingsNs280) (r : ℕ) [Fact r.Prime] Z a (S : Subgroup (GL (Fin D.n) ℚ_[r])), IsPolynomialRingsNeZeroPred D → 3 < r → MatrixLinearNs2454 D Z a →
  IsClosed (S : Set (GL (Fin D.n) ℚ_[r])) → (∀ i j (t : ℚ_[r]) g, i ≠ j → g.1 = tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z i j) → g ∈ S) →
  (∀ s ∈ S, ∀ Y g, IsNilpotent (ad D.L _ Y) → g.1 = tot_deg_exists_of_mvpoly_poly_lem_8 D Y → Tendsto (fun m : ℕ => s ^ m * g * (s ^ m)⁻¹) atTop (𝓝 1) → g ∈ S) →
    (∃ j, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * r ^ j), ∃ g ∈ S, g.1 = E.core_arithmetic_eq_lem_218 (matrixMatrixDef_106 γ)) ∧
      CoreArithmeticNs4008 D ⊆ closure (artin_galois_iff_lem_86 '' {α ∈ E.CoreArithmeticNs1252 D r 3 | ∃ g ∈ S, g.1 = E.core_arithmetic_eq_lem_218 α})
def IsConvexMeasureEqPred250 : Prop := ConvexMeasureStruct90 → PolynomialRingsStruct452 → E.MvpolyPolyContStruct4 → AnalyticSubmoduleStruct → IsConvexMeasureEqPred150
def IsConvexMeasureExistsPred56 : Prop := ComplexAnalyticNs36 fun c D X => ∃ (p : ℕ → IsPolynomialRingsEqPred490 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ i, 0 < m i ∧ ConvexMeasureGenNs D 1 (arithmeticAction γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, ConvexMeasureGenNs D 1 y (p i) → m i ≤ {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | ConvexMeasureGenNs D c (arithmeticAction γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
def IsMatrixEqPred22 : Prop := ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsCardNePred2 → IsConvexMeasureExistsPred44 → IsCoprimeMemPred4 → IsMeasurableNcardAbsExistsPred → IsPolynomialRingsEqPred18 → IsAbsEventuallyPred4 → IsArtinGaloisExistsPred130 → PolynomialRingsNs1888 → ConvexMeasureStruct90 → IsPrimeExistsPred224 → E.IsMatrixLinearExistsPred252 → IsConvexMeasureEqPred150 → IsConvexMeasureExistsPred56 → IsBijExistsPred2

structure CoreArithmeticNs3620 (D : PolynomialRingsNs280) (J : IsPolynomialRingsEqPred490 D.n ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (e f : ι → IsPolynomialRingsEqPred490 D.n ℂ) : Prop where
  det : A.det ≠ 0 ∧ J ∈ D.X
  rel : ∀ i j, ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ f i = -(A i j • f i) ∧
    (i ≠ j → ad D.L ℂ (e i) *ᵥ f j = 0)
  matrix_linear_exists_lem_198 : ∀ i, e i ≠ 0 ∧ ∃ c : ℂ, (N.mvpolyPolyDef_720 D J).map ofReal *ᵥ star (e i) = c • f i
  gen : ∀ W, Lie.Sub D.L W → (∀ i, e i ∈ W ∧ f i ∈ W) → W = ⊤
def IsConvexMeasureExistsPred110 : Prop := ∀ D J m (A : CoreArithmeticNs1920 m ℤ) e f, CoreArithmeticNs3620 D J A e f → ∃ e' f', CoreArithmeticNs3620 D J A e' f' ∧
  ∀ i, ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ e' i = 0 ∨ ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ e' i = I • e' i
def CoreArithmeticNs2398 (D : PolynomialRingsNs280) (g : CoreArithmeticNs1920 D.n ℝ) : Prop := ∀ (m : ℕ) (W : Submodule ℂ ((Fin m → Fin D.n) → ℂ)),
  (∀ h ∈ CoreArithmeticNs4008 D, ∀ w ∈ W, CombinatoricsGraphNs1064.G.rho (Fin m) (h.map ofReal) *ᵥ w ∈ W) → ∀ w ∈ W, CombinatoricsGraphNs1064.G.rho (Fin m) (g.map ofReal) *ᵥ w ∈ W
def IsAbelianHeightsEqPred454 : Prop := ∀ (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) (q : ℕ), D.MatrixLinearNs62 D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → CoreArithmeticNs2398 D (artin_galois_iff_lem_86 α)
def IsNcardExistsPred28 : Prop := ∀ D J m (A : CoreArithmeticNs1920 m ℤ) e f, CoreArithmeticNs3620 D J A e f → ∀ g, CoreArithmeticNs1730 D g → CoreArithmeticNs2398 D g → g ∈ CoreArithmeticNs4008 D
def IsConvexMeasureEqPred128 : Prop := IsPolynomialRingsIffPred → IsAbelianHeightsEqPred454
def IsComplexAnalyticEqPred76 : Prop := IsPolynomialRingsIffPred → IsConvexMeasureExistsPred110 → IsNcardExistsPred28

end PureShimura.CoreArithmeticNs3740
