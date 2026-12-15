import Proofs.ArtinGalois.PureShimuraBoundsMvpolyPolyStruct254
import Proofs.ArtinGalois.TensorLiouvilleNs194ArtinGaloisNs2926
import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs2102
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open TensorLiouvilleNs194 (ArtinGaloisNs2926)
open AbelianHeightsNs16 (CoreArithmeticNs1810 ConvexMeasureNs1494)

section
variable {κ μ : Type} [Fintype μ] {N : ℕ} (Φ : MvPolynomial (κ ⊕ Option μ) ℂ)
def ev (x : κ → ℂ) (t₀ : ℂ) (t : μ → ℂ) : ℂ := eval (Sum.elim x fun o => o.elim t₀ t) Φ
def CoreArithmeticInjNs2 (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ t₀ t, ev Φ x t₀ t = ∏ q, (t₀ - t ⬝ᵥ u q)
def ConvexMeasureNs736 (j : ℕ) (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ s : ℂ, s ≠ 0 → CoreArithmeticInjNs2 Φ (s • x) (s ^ j • u)
variable (D : PolynomialRingsNs280) (M k : ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → μ → ℂ)
def CombinatoricsGraphNs820 (γ : matrixLinearDef_768 D.n) (q q' : Fin N) : Prop := ∀ y ∈ D.X, u (arithmeticAction γ y) q = D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ k • u y q'
def PolynomialRingsNs1658 : Prop := (∀ q a, (u · q a) ∈ D.IsNormAbsExistsPred8) ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ e : Equiv.Perm (Fin N), ∀ q, CombinatoricsGraphNs820 D k u γ q (e q)
def ConvexMeasureNs1758 (Γ : Subgroup (matrixLinearDef_768 D.n)) (o : Fin N) : Prop := PolynomialRingsNs1658 D M k u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M ∧
  (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ ∈ Γ ↔ CombinatoricsGraphNs820 D k u γ o o) ∧ ∀ q, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, CombinatoricsGraphNs820 D k u γ o q
variable [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (j : ℕ)
def ArtinGaloisNs2824 : Prop := (∀ y ∈ D.X, ConvexMeasureNs736 Φ j (θ y) (u y)) ∧ ∃ C : ℝ, ∀ y ∈ D.X, ‖u y‖ ≤ C * ‖θ y‖ ^ j
end
def artinGaloisDef_98 {κ μ : Type} (𝒯 : Finset (Finset κ)) (j : ℕ) (x : κ → ℂ) (v : μ → ℂ) (c : {p : κ // {p} ∈ 𝒯} × (κ ⊕ μ)) : ℂ :=
  c.2.elim (fun i => x c.1 ^ j * x i) fun a => x c.1 * v a
section
variable (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) (w : ℕ) {ι : Type} [Fintype ι] (Z : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ)
def MatrixLinearNs2330 : Prop := ∀ i φ, φ ∈ D.IsNormAbsExistsPred8 → CoreArithmeticNs1810 D Γ (w * i) φ → ∀ x ∈ D.X, ∃ (e : ℕ) (P Q : MvPolynomial ι ℂ), P.IsHomogeneous (e + i) ∧
  Q.IsHomogeneous e ∧ eval (Z x) Q ≠ 0 ∧ ∀ y ∈ D.X, φ y * eval (Z y) Q = eval (Z y) P
structure PolynomialRingsNs1660 (b : ℕ) : Prop where
  polynomial_rings_iff_lem_218 : ∀ i, D.ComplexAnalyticNs154 (Z · i) ∧ CoreArithmeticNs1810 D Γ w (Z · i) ∧ CombinatoricsGraphNs1064.AbelianHeightsNs314 D w (Z · i)
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, ConvexMeasureNs1122 (Z x) (Z y) → ∃ γ ∈ Γ, y = arithmeticAction γ x
  IsAbsExistsPred156 : ∃ S : Set ι, (∀ y ∈ D.X, ∃ p ∈ S, Z y p ≠ 0) ∧ ∀ z : ι → ℂ, (∃ p ∈ S, z p ≠ 0) →
    (∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (Z y) P = 0) → eval z P = 0) → z ∈ ArtinGaloisNs2926 D.X Z
  supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 b (· ∈ ArtinGaloisNs2926 D.X Z)
end
def IsPolynomialRingsEqPred1150 (P : ∀ (D : PolynomialRingsNs280) (_ _ r : ℕ), (IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) → Finset (Finset (Fin r)) → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) M k r θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → ConvexMeasureNs1494 D M θ k → P D M k r θ 𝒯
def Pair {n : ℕ} (L : MatrixMatrixSumStruct n) (J : Fin n → ℝ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r r' : ℕ) (Θ : Fin r' → MatrixLinearNs718 L J → ℂ) (θ : Fin r → MatrixLinearNs718 L J → ℂ) (g : Fin r → Fin r') (ζ : ℂ) (Z : (Fin n → ℝ) → Fin r' → ℂ),
    g.Injective ∧ MvpolyPolyStruct254 L J Θ Λ R ζ ∧ ArtinGaloisNs80 L J θ M R ζ ∧
      ∀ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, cone_2 L J Θ {y} = ArtinGaloisNs2926 {y} Z ∧ cone_2 L J θ {y} = ArtinGaloisNs2926 {y} fun x => Z x ∘ g

def IsArtinGaloisExistsPred236 : Prop := IsPolynomialRingsEqPred1150 fun D M k r _ _ => ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ b w, ContainsSpecialLinear b → D.n ≤ b → r ≤ b → k ≤ b → A 1 b ≤ w → ∀ y ∈ D.X,
  ∃ f ∈ D.IsNormAbsExistsPred8, CoreArithmeticNs1810 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, β ∉ Γ → f (arithmeticAction β y) = 0
def IsArtinGaloisExistsPred272 : Prop := ∀ (D : PolynomialRingsNs280) M w d, ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M, 3 ∣ M → Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, CoreArithmeticNs3740.CoreArithmeticStepNs2 D Γ 1 w (f · i)) → PolynomialRingsNs1402.MatrixLinearNs1928 D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.IsNormAbsExistsPred8, CoreArithmeticNs1810 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, β ∉ Γ → f (arithmeticAction β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M)) → Fin m → ℂ), ∃ o, ConvexMeasureNs1758 D M w u Γ o
def IsMvpolyPolyAbsExistsPred12 : Prop := ∀ (D : PolynomialRingsNs280) M k (κ μ : Type) [Fintype μ] (θ : _ → κ → ℂ) j N (u : _ → Fin N → μ → ℂ), ConvexMeasureNs1494 D M θ k → PolynomialRingsNs1658 D M (k * j) u →
  ∃ Φ : MvPolynomial (κ ⊕ Option μ) ℂ, Φ.totalDegree ≤ N * (j + 1) ∧ ∀ y ∈ D.X, ConvexMeasureNs736 Φ j (θ y) (u y)
def IsAnalyticDerivExistsPred : Prop := ∀ (κ μ : Type) [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) x (u : Fin N → μ → ℂ), CoreArithmeticInjNs2 Φ x u →
  (∀ v, (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = u q) ∧ (u.Injective → (∃ t, Function.Injective fun q => t ⬝ᵥ u q) ∧
    ∀ u' : Fin N → μ → ℂ, CoreArithmeticInjNs2 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e) ∧ ∀ t q,
      ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t = ∏ q' ∈ Finset.univ.erase q, (t ⬝ᵥ u q - t ⬝ᵥ u q') ∧
        ∀ a, ev (pderiv (.inr (some a)) Φ) x (t ⬝ᵥ u q) t = -(u q a * ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t)
def IsCompactNormExistsPred : Prop := ∀ e (κ μ : Type) [Fintype κ] [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (x : (Fin e → ℂ) → κ → ℂ) w u₀,
  AnalyticAt ℂ x w → CoreArithmeticInjNs2 Φ (x w) u₀ → u₀.Injective → (∀ᶠ v in 𝓝 w, ∃ u : Fin N → μ → ℂ, CoreArithmeticInjNs2 Φ (x v) u) →
    ∃ u : _ → Fin N → μ → ℂ, AnalyticAt ℂ u w ∧ u w = u₀ ∧ ∀ᶠ v in 𝓝 w, CoreArithmeticInjNs2 Φ (x v) (u v)
def IsMatrixLinearNeZeroPred52 : Prop := ∀ e (σ I : Type) [Fintype σ] [Finite I] [Nonempty I] (Ω : Set (Fin e → ℂ)) (S : (Fin e → ℂ) → Set (σ → ℂ)), IsOpen Ω →
  Convex ℝ Ω → (∀ w ∈ Ω, ∃ g : I → (Fin e → ℂ) → σ → ℂ, (∀ i, AnalyticAt ℂ (g i) w) ∧ (Function.Injective fun i => g i w) ∧
    ∀ᶠ v in 𝓝 w, S v = Set.range (g · v)) → ∃ g, AnalyticOnNhd ℂ g Ω ∧ ∀ v ∈ Ω, g v ∈ S v
def IsPolyExistsPred36 : Prop := ∀ (D : PolynomialRingsNs280) M k (κ μ : Type) [Fintype κ] [Fintype μ] (θ : _ → κ → ℂ) j N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ),
  (∀ i, D.ArtinGaloisNs1316 M k (θ · i)) → (∀ y ∈ D.X, θ y ≠ 0 ∧ ∃ u : Fin N → μ → ℂ, u.Injective ∧ ConvexMeasureNs736 Φ j (θ y) u) →
    ∃ u : _ → Fin N → μ → ℂ, PolynomialRingsNs1658 D M (k * j) u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ ArtinGaloisNs2824 Φ D u θ j
def FinrankSubmoduleDetStruct : Prop := ∀ (σ : Type) [Fintype σ] R t (S : (σ → ℂ) → Prop) (E : (σ → ℂ) × (σ → ℂ) → Prop), ContainsSpecialLinear R → Fintype.card σ ≤ R → t ≤ R →
  IsArtinGaloisEqPred1512 R S → IsArtinGaloisEqPred1512 R E → (∀ a : Fin (t + 1) → σ → ℂ, (∀ i, S (a i)) → ∃ i l, i ≠ l ∧ E (a i, a l)) →
    ∀ a, S a → ∃ a', S a' ∧ IsArtinGaloisEqPred1018 ℂ (A 9 R) a' ∧ (E (a, a') ∨ E (a', a))
def IsPolynomialRingsEventuallyPred22 : Prop := IsPolynomialRingsEqPred1150 fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, ContainsSpecialLinear b → D.n + r + j + N + m ≤ b → IsAbsExistsPred132 D M b →
  IsArtinGaloisEqPred1512 b (· ∈ ArtinGaloisNs2926 D.X θ) → ConvexMeasureNs1758 D M (k * j) u Γ o → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o', PolynomialRingsNs8 (A 20 b) Φ ∧ ConvexMeasureNs1758 D M (k * j) u' Γ o' ∧ ArtinGaloisNs2824 Φ D u' θ j
def mvpolyPolyDef_1148 : Prop := IsPolynomialRingsEqPred1150 fun D M k r θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, 0 < j → ContainsSpecialLinear b →
  r + j + m ≤ b → IsArtinGaloisEqPred1512 b (· ∈ ArtinGaloisNs2926 D.X θ) → PolynomialRingsNs8 b Φ → ConvexMeasureNs1758 D M (k * j) u Γ o → ArtinGaloisNs2824 Φ D u θ j →
    PolynomialRingsNs1660 D Γ (k * (j + 1)) (fun y => artinGaloisDef_98 𝒯 j (θ y) (u y o)) (A 1 b)
def LinIndepAbsStruct : Prop := IsPolynomialRingsEqPred1150 fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → ConvexMeasureNs1758 D M (k * j) u Γ o →
  MatrixLinearNs2330 D Γ (k * (j + 1)) fun y => artinGaloisDef_98 𝒯 j (θ y) (u y o)
def IsArtinGaloisExistsPred424 : Prop := ∀ b, ContainsSpecialLinear b → ∃ ζ, ∀ (D : PolynomialRingsNs280), ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ w (ι : Type) [Fintype ι] (Z : _ → ι → ℂ) r (e : Fin r ≃ ι), 0 < w →
  w + r ≤ b → PolynomialRingsNs1660 D Γ w Z b → MatrixLinearNs2330 D Γ w Z → ∃ Θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ, MvpolyPolyStruct254 D.L D.y₀ Θ Γ (A 20 b) ζ ∧
    ∀ y ∈ D.X, cone_2 D.L D.y₀ Θ {y} = ArtinGaloisNs2926 {y} fun x => Z x ∘ e
def PolynomialRingsNs1500 : Prop := ∀ n (L : MatrixMatrixSumStruct n) J r (θ : Fin r → MatrixLinearNs718 L J → ℂ) Λ R ζ Γ V, MvpolyPolyStruct254 L J θ Λ R ζ → Λ ≤ Γ → Closed2 L J Γ V →
  ∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ IsMvpolyPolyCoeffExistsPred22 L J θ K δ V
def IsMvpolyPolyAbsExistsPred10 : Prop := CoreArithmeticNs186 fun L J M s => ∀ Γ, WittSubspaceNs16 L J Γ s → Pair L J (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J M) M (ackermannBound s)
def IsComplexAnalyticEqPred332 : Prop := IsArtinGaloisExistsPred236 → IsArtinGaloisExistsPred272 → IsPolynomialRingsEventuallyPred22 → mvpolyPolyDef_1148 → LinIndepAbsStruct → IsArtinGaloisExistsPred424 → ∀ F, ArtinGaloisStruct214 F → PolynomialRingsNs1402.CardNcardAbsStruct2 F → IsMvpolyPolyAbsExistsPred10
def IsMvpolyPolyMatrixEventuallyPred : Prop := PolynomialRingsNs1500 → IsMvpolyPolyAbsExistsPred10 → WittSubspaceNs138 → IsArtinGaloisExistsPred226

end PureShimuraBounds.PolynomialRingsNs2102
