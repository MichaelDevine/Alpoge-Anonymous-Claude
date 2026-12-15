import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144
import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial Filter Topology Metric
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)

def ArtinGaloisNs2926 {B μ : Type} (X : Set B) (p : B → μ → ℂ) : Set (μ → ℂ) := {x | ∃ y ∈ X, ∃ s : ℂ, s ≠ 0 ∧ x = s • p y}
def MatrixLinearNs98 {κ μ : Type} (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : μ → ℂ := fun m => eval x (a m)
section
variable {B κ μ : Type} (X : Set B) (θ : B → κ → ℂ)
def MatrixLinearNs92 (p : B → μ → ℂ) : Prop := ∀ x ∈ X, p x ≠ 0 ∧ ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ), (∀ i, (P i).IsHomogeneous e) ∧
  eval (p x) (P t) ≠ 0 ∧ ∀ y ∈ X, (∀ i, θ y i * eval (p y) (P t) = θ y t * eval (p y) (P i)) ∧ (eval (p y) (P t) ≠ 0 → θ y t ≠ 0)
def CoreArithmeticNs818 (K : Set ℂ) (w ω : ℕ) (W : Set B) : Prop := ∀ c : Fin (w + 2) → κ, ∃ Q, Q ≠ 0 ∧ PolynomialRingsNs232 K ω Q ∧ ∀ y ∈ W, eval (θ y ∘ c) Q = 0
end
structure CoreArithmeticNs3170 {κ μ : Type} [Fintype κ] (Y : Set (κ → ℂ)) (Y' : Set (μ → ℂ)) (k : ℕ) (a : μ → MvPolynomial κ ℂ) : Prop where
  hom : ∀ m, (a m).IsHomogeneous k
  im : MatrixLinearNs98 a '' Y = Y'
  inj : ∀ x ∈ Y, ∀ x' ∈ Y, ConvexMeasureNs1122 (MatrixLinearNs98 a x) (MatrixLinearNs98 a x') → ConvexMeasureNs1122 x x'
  core_arithmetic_eq_lem_19028 : ∀ x ∈ Y, ∀ w : κ → ℂ, (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * w i = 0) →
    (∀ m, ∑ i, eval x (pderiv i (a m)) * w i = 0) → w = 0
section
variable {N : ℕ} {μ : Type} [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ)
def sum_eq_lem_420 : Prop := ∀ v ∈ Ω, ∀ q₀, ConvexMeasureNs1122 (p v) q₀ → ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧
  (∀ᶠ q in 𝓝 q₀, q ∈ ArtinGaloisNs2926 Ω p → ConvexMeasureNs1122 (p (Ψ q)) q) ∧ ∀ᶠ z in 𝓝 (v, q₀), ConvexMeasureNs1122 (p z.1) z.2 → Ψ z.2 = z.1
def IsAnalyticExistsPred : Prop := ∀ v ∈ Ω, ∀ v' ∈ Ω, ConvexMeasureNs1122 (p v) (p v') → ∃ g, AnalyticOnNhd ℂ g Ω ∧ g v = v' ∧ ∀ w ∈ Ω, g w ∈ Ω ∧ ConvexMeasureNs1122 (p w) (p (g w))
def IsMvpolyPolyDiffOnExistsPred : Prop := ∀ u : ℂ → μ → ℂ, DifferentiableOn ℂ u (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, u t ∈ ArtinGaloisNs2926 Ω p) → ∀ v ∈ Ω,
  ConvexMeasureNs1122 (p v) (u 0) → ∃ y : ℂ → Fin N → ℂ, y 0 = v ∧ DifferentiableOn ℂ y (ball 0 1) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ Ω ∧ ConvexMeasureNs1122 (p (y t)) (u t)
end
def ArtinGaloisStruct382 (P : ∀ (D : PolynomialRingsNs280) (_ : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ], (IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) → ℕ → (μ → MvPolynomial κ ℂ) → Prop) : Prop :=
  IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ (μ : Type) [Fintype μ] k (a₀ : μ → MvPolynomial κ ℂ), 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
    MatrixLinearNs92 D.X θ (fun y => MatrixLinearNs98 a₀ (θ y)) → P D M κ μ θ k a₀

def IsAnalyticEqPred2 : Prop := IsZetaLseriesLtPred2 fun D _ _ _ θ => ∀ c : ComplexAnalyticNs6.ComplexAnalyticNs30 D, AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω ∧ sum_eq_lem_420 c.Ω (fun v => θ (c.pt v)) ∧
  IsAnalyticExistsPred c.Ω fun v => θ (c.pt v)
def MvpolyPolyAnalyticStruct6 : Prop := ∀ N (κ μ : Type) [Fintype κ] [Fintype μ] (Ω : Set (Fin N → ℂ)) (θ : (Fin N → ℂ) → κ → ℂ) k
  (a₀ : μ → MvPolynomial κ ℂ), IsOpen Ω → AnalyticOnNhd ℂ θ Ω → sum_eq_lem_420 Ω θ → 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
  MatrixLinearNs92 Ω θ (fun v => MatrixLinearNs98 a₀ (θ v)) → CoreArithmeticNs3170 (ArtinGaloisNs2926 Ω θ) (ArtinGaloisNs2926 Ω fun v => MatrixLinearNs98 a₀ (θ v)) k a₀ ∧
    ∀ a, CoreArithmeticNs3170 (ArtinGaloisNs2926 Ω θ) (ArtinGaloisNs2926 Ω fun v => MatrixLinearNs98 a₀ (θ v)) k a → sum_eq_lem_420 Ω fun v => MatrixLinearNs98 a (θ v)
def IsSchemesCurvesExistsPred116 : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ), IsOpen Ω → sum_eq_lem_420 Ω p → IsAnalyticExistsPred Ω p → IsMvpolyPolyDiffOnExistsPred Ω p
def IsMvpolyPolyMemPred14 : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (f : ℂ × (Fin N → ℂ) → μ → ℂ), IsOpen Ω → Bornology.IsBounded Ω →
  DifferentiableOn ℂ f (ball 0 1 ×ˢ Ω) → IsMvpolyPolyDiffOnExistsPred Ω (fun v => f (0, v)) →
  (∀ v ∈ Ω, f (0, v) ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, f (t, v) ∈ ArtinGaloisNs2926 Ω fun v => f (0, v)) →
    ∀ v ∈ Ω, ∃ c : ℂ, deriv (fun t => f (t, v)) 0 = c • f (0, v)
def IsMvpolyPolyHasDerivEventuallyPred2 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) b (P Q : MvPolynomial σ ℂ), IsArtinGaloisEqPred1512 R S → S b →
  (∀ m, IsAlgebraic ℚ (P.coeff m) ∧ IsAlgebraic ℚ (Q.coeff m)) → Transcendental ℚ (eval b P / eval b Q) →
  ∃ c : ℂ → σ → ℂ, c 0 = b ∧ DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def IsExpNormExistsPred6 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P : MvPolynomial σ ℂ), ContainsSpecialLinear R → Fintype.card σ ≤ R → IsArtinGaloisEqPred1512 R S →
  P.totalDegree ≤ R → (∀ x, S x → IsArtinGaloisEqPred1018 ℂ (A 9 R) x → eval x P = 0) → ∀ x, S x → eval x P = 0
def IsCardExistsPred134 : Prop := ArtinGaloisStruct382 fun D _ κ μ _ _ θ k a₀ => ∀ R, ContainsSpecialLinear R → Fintype.card κ ≤ R → Fintype.card μ ≤ R → k ≤ R →
  IsArtinGaloisEqPred1512 R (· ∈ ArtinGaloisNs2926 D.X θ) → IsArtinGaloisEqPred1512 R (· ∈ ArtinGaloisNs2926 D.X fun y => MatrixLinearNs98 a₀ (θ y)) → ∃ a : μ → MvPolynomial κ ℂ,
    (∀ m, (a m).IsHomogeneous k ∧ PolynomialRingsNs8 (A 90 R) (a m)) ∧ ∀ y ∈ D.X, ConvexMeasureNs1122 (MatrixLinearNs98 a₀ (θ y)) (MatrixLinearNs98 a (θ y))
structure ComplexAnalyticNs30 (D : PolynomialRingsNs280) {κ : Type} {r : ℕ} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ) (Θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (k l : ℕ)
    (a : Fin r × Fin r → MvPolynomial κ ℂ) : Prop where
  cone : ∀ y ∈ D.X, cone_2 D.L D.y₀ θ' {y} = ArtinGaloisNs2926 {y} Θ
  hom : 0 < k ∧ ∀ m, (a m).IsHomogeneous k
  par : ∀ y ∈ D.X, ConvexMeasureNs1122 (fun m : Fin r × Fin r => Θ y m.1 * Θ y m.2 ^ l) (MatrixLinearNs98 a (θ y))
  inv : MatrixLinearNs92 D.X θ Θ
def IsMatrixLinearExistsPred482 : Prop := ∀ (D : PolynomialRingsNs280) M k₀ n (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ) r θ' R ζ, 0 < M → 3 ∣ M → MatrixLinearNs826.ComplexAnalyticNs18 M k₀ θ → ContainsSpecialLinear R → k₀ ≤ R →
  ArtinGaloisNs80 D.L D.y₀ (r := r) θ' M R ζ → ∃ Θ k a, k ≤ R ∧ ComplexAnalyticNs30 D θ θ' Θ k (k₀ - 1) a ∧ MatrixLinearNs92 D.X θ (fun y => MatrixLinearNs98 a (θ y)) ∧
    IsArtinGaloisEqPred1512 (A 9 R) (· ∈ ArtinGaloisNs2926 D.X fun y => MatrixLinearNs98 a (θ y))
def IsMvpolyPolyLinIndepExistsPred : Prop := ∀ (B κ ν : Type) [Fintype κ] [Fintype ν] (θ : B → κ → ℂ) (K K' : IntermediateField ℚ ℂ) (w ω k b : ℕ) (W : Set B)
  (g : ν → Fin (w + 2) → MvPolynomial κ ℂ), K ≤ K' → K.relrank K' ≤ b → Fintype.card κ ≤ b → Fintype.card ν ≤ b → w ≤ b → k ≤ b →
  16 ≤ b → CoreArithmeticNs818 θ K' w ω W → (∀ j i, (g j i).IsHomogeneous k ∧ ∀ m, (g j i).coeff m ∈ K') →
    ∃ P, P ≠ 0 ∧ PolynomialRingsNs232 K (absDef_436 2 b * (ω + 1) ^ b) P ∧ ∀ y ∈ W, ∀ j, eval (MatrixLinearNs98 (g j) (θ y)) P = 0
def IsCardExistsPred108 : Prop := ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] r θ θ' Θ k l a, ComplexAnalyticNs30 D (κ := κ) (r := r) θ θ' Θ k l a → ∀ Y w ω,
  MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) Y → CoreArithmeticNs818 Θ Set.univ w ω Y → ∃ ω', CoreArithmeticNs818 θ Set.univ w ω' Y
def FinrankLinIndepLogStruct (D : PolynomialRingsNs280) (M : ℕ) {κ : Type} [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ Γ, D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ → Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → ∀ V, Closed2 D.L D.y₀ Γ V → (∃ δ, PolynomialRingsNs2300 D.X θ Set.univ δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree d K → ζ ∈ K → PolynomialRingsNs2300 D.X θ K δ V →
    {W | Optimal D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | Optimal D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, Optimal D.L D.y₀ Γ V W →
        (∃ w ≤ Fintype.card κ, W ⊆ D.X ∧ CoreArithmeticNs818 θ K w ω W ∧ ∀ Z, W ⊆ Z →
          (∀ Y ⊆ Z, MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) Y → ∃ ω', CoreArithmeticNs818 θ Set.univ w ω' Y) → Comp2 D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | WittSubspaceNs904 D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ IsSubmoduleAbsExistsPred56 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def IsCardLePred56 : Prop := IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → MatrixLinearNs2372.F.Spec D.X θ (F.artinGaloisDef_1598 D M) (F.artinGaloisDef_1410 D M) (F.IsArtinGaloisExistsPred406 D M) ζ →
  F.ArtinGaloisNs2300 D M θ b C → F.IsArtinGaloisExistsPred138 D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    FinrankLinIndepLogStruct D M θ ζ (fun δ e => (absDef_436 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def PolynomialRingsStruct412 : Prop := ∀ (D : PolynomialRingsNs280) M (κ : Type) [Fintype κ] r θ θ' Θ k l a (ζ ζ' : ℂ) b C C' inf_place_fld_8, ComplexAnalyticNs30 D (κ := κ) (r := r) θ θ' Θ k l a →
  16 ≤ b → Fintype.card κ ≤ b → r ≤ b → k ≤ b → PolynomialRingsNs410 b ζ → IsAlgebraic ℚ ζ' → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ζ}) →
  FinrankLinIndepLogStruct D M θ ζ C inf_place_fld_8 → (∀ δ e, absDef_436 3 b * (C (k * δ) (b * e) + C (k * δ) 1 + 1) ^ b ≤ C' δ e) → ConvexMeasureNs48 D.L D.y₀ θ' M ζ' C' inf_place_fld_8
def IsArtinGaloisExistsPred230 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∀ M R r (θ : Fin r → MatrixLinearNs718 L J → ℂ) ζ, ArtinGaloisNs80 L J θ M R ζ →
  ∃ θ' : Fin r → MatrixLinearNs718 L J' → ℂ, ArtinGaloisNs80 L J' θ' M R ζ ∧ ∀ c k, ConvexMeasureNs48 L J' θ' M ζ c k → ConvexMeasureNs48 L J θ M ζ c k
def IsMatrixLinearEqPred862 : Prop := F.IsArtinGaloisLtPred6 → K.IsPolyDiscrFinrankExistsPred2 → K.IsPolynomialRingsEqPred1502 → IsCardLePred56 → IsArtinGaloisExistsPred230 → IsMatrixLinearExistsPred482 → IsCardExistsPred134 → PolynomialRingsStruct412 → ∀ F, ArtinGaloisStruct214 F → RelativeForm

end PureShimuraBounds.TensorLiouvilleNs194
