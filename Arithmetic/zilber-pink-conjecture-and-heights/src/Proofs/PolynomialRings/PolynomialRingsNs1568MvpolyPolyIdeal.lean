import Proofs.ArtinGalois.CoreArithmeticNs3740PolynomialRingsNs234
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568
open Matrix MvPolynomial
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred IsPolynomialRingsExistsPred436 PolynomialRingsNs234 IsArtinGaloisMemPred48 IsMvpolyPolyIdealExistsPred158 IsExpExistsPred16
open CombinatoricsGraphNs1064 (matrixMatrixDef_4)

def MvpolyPolyIdealStruct6 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime → ∀ h ∉ P,
  zeroLocus ℂ P ⊆ closure {x ∈ zeroLocus ℂ P | eval x h ≠ 0}
def IsPolynomialRingsExistsPred364 : Prop := ∀ (E B : Type) [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
  (p : E → B) (U : Set B) (G : Set (E → E)), Continuous p → IsOpen U → IsLocalHomeomorphOn p (p ⁻¹' U) →
  (∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x) →
  (∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) → IsCoveringMapOn p U
def PolynomialRingsStruct108 : Prop := ∀ (R : Type) [CommRing R] (ι : R →+* ℂ) (d : R →+ ℂ), Function.Injective ι →
  (∀ a b, d (a * b) = ι a * d b + ι b * d a) → ∃ δ : Derivation ℚ ℂ ℂ, ∀ a, δ (ι a) = d a
def IsDiffOnDiffDerivNeZeroPred : Prop := ∀ (e r : ℕ) (Ω : Set (Fin e → ℂ)) (z : (Fin e → ℂ) → Fin r → ℂ), IsOpen Ω → DifferentiableOn ℂ z Ω →
  Dense {c : Fin e → Fin r → ℂ | ∀ v ∈ Ω, z v ≠ 0 → of c *ᵥ z v = 0 → ∀ ξ, of c *ᵥ fderiv ℂ z v ξ = 0 → ξ = 0}

section
variable (D : PolynomialRingsNs280) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ)
def towerBound : Set (Fin (deriv_eq_zero_lem D) → ℂ) := {v | ∑ i, v i • β i ∈ D.co D.y₀ '' D.X}
def IsConvexMeasureExistsPred2 (v : Fin (deriv_eq_zero_lem D) → ℂ) : IsPolynomialRingsEqPred490 D.n ℝ := Function.invFunOn (D.co D.y₀) D.X (∑ i, v i • β i)
def ArtinGaloisNs2734 (M w : ℕ) (s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ) (𝔇 : MvPolynomial (Fin (deriv_eq_zero_lem D + 1)) ℂ) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := ComplexAnalyticNs18 D β ∧
  (∃ m, D.ArtinGaloisNs1316 M m h ∧ m + (w * (deriv_eq_zero_lem D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * deriv_dvd_lem D β s y
end
def IsMvpolyPolyValIffPred2 : Prop := ∀ D : PolynomialRingsNs280, (∃ β, ComplexAnalyticNs18 D β) ∧ Set.InjOn (D.co D.y₀) D.X ∧ ∀ β, ComplexAnalyticNs18 D β → IsOpen (towerBound D β) ∧ Convex ℝ (towerBound D β) ∧
  Bornology.IsBounded (towerBound D β) ∧ ContinuousOn (IsConvexMeasureExistsPred2 D β) (towerBound D β) ∧
    ∃ cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ, ContinuousOn cd D.X ∧ ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
def IsDiffOnDiffDetExistsPred : Prop := ∀ (D : PolynomialRingsNs280) β, ComplexAnalyticNs18 D β → ∃ C : ℝ, ∀ φ : (Fin (deriv_eq_zero_lem D) → ℂ) → Fin (deriv_eq_zero_lem D) → ℂ,
  DifferentiableOn ℂ φ (Metric.ball 0 1) → Set.MapsTo φ (Metric.ball 0 1) (towerBound D β) →
    ‖(fderiv ℂ φ 0).det‖ ^ 2 ≤ C * matrixMatrixDef_4 D (IsConvexMeasureExistsPred2 D β (φ 0))
def MvpolyPolyMatrixStruct36 : Prop := ∀ (D D' : PolynomialRingsNs280) α (N : ℕ) β β', D'.MatrixLinearNs62 D α → (∀ i k, (α i k).den ∣ N) → 0 < N → ComplexAnalyticNs18 D β → ComplexAnalyticNs18 D' β' →
  Set.SurjOn (coreArithmeticDef_224 α) D'.X D.X ∧ ∃ (h : deriv_eq_zero_lem D' = deriv_eq_zero_lem D) (J : IsPolynomialRingsEqPred490 D'.n ℝ → Matrix (Fin (deriv_eq_zero_lem D')) (Fin (deriv_eq_zero_lem D')) ℂ),
    (∀ y ∈ D'.X, (J y).det ≠ 0) ∧ D'.ComplexAnalyticNs154 (fun y => (J y).det) ∧ (∀ f, D.ComplexAnalyticNs154 f → D'.ComplexAnalyticNs154 (fun x => f (coreArithmeticDef_224 α x)) ∧ ∀ y ∈ D'.X, ∀ i,
      matrix_eq_lem_36 D' (β' i) (fun x => f (coreArithmeticDef_224 α x)) y = ∑ k, J y i k * matrix_eq_lem_36 D (β (k.cast h)) f (coreArithmeticDef_224 α y)) ∧ ∀ M k f, D.ArtinGaloisNs1316 M k f →
        D'.ArtinGaloisNs1316 (M * N ^ 2 * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs) k fun y => (J y).det ^ k * f (coreArithmeticDef_224 α y)
def IsPolynomialRingsExistsPred436 : Prop := IsPolynomialRingsEqPred1054 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, ComplexAnalyticNs64 D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ (∃ h, ArtinGaloisNs2734 D β M w s 𝔇 h) ∧
    ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ CombinatoricsGraphNs12 D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (deriv_eq_zero_lem D + 1) + 1) (fun y => d * (lam * deriv_dvd_lem D β s y ^ w)) s
def IsLogCardExistsPred10 (S : WittSubspaceNs1120) : Prop := ∀ D₀, CoreArithmeticNs3740.ArtinGaloisNs72 D₀ → ∀ n, ∃ (c : ℕ) (r : PolynomialRingsNs280 → ℕ → ℕ)
  (z : ∀ D M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, CoreArithmeticNs40 D M w (z D M) ((X + 2) ^ c) ∧ PolynomialRingsNs988 D M w ((S.C D).θ M) (z D M) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
    ∃ s 𝔇 β h, ComplexAnalyticNs64 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ArtinGaloisNs2734 D β M w s 𝔇 h) ∧
  ∀ D' ι' M', IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.ComplexAnalyticNs154 j ∧ CoreArithmeticNs6 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (coreArithmeticDef_224 α y)) (z D' M')
theorem polynomial_rings_eq_lem_308 (S : WittSubspaceNs1120) (h : IsLogCardExistsPred10 S) : CoreArithmeticNs3740.IsLogCardExistsPred10 S := fun D₀ h₀ n => by
  obtain ⟨c, r, z, hz⟩ := h D₀ h₀ n
  refine ⟨c, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ h_step_hyp_60028 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ h_step_hyp_60028; ⟨s, 𝔇, h5⟩, h4⟩
def IsPolynomialRingsEqPred1170 : Prop := IsMvpolyPolyValIffPred2 → NcardNormAbsStruct
def IsPolynomialRingsEqPred1500 : Prop := IsMvpolyPolyValIffPred2 → CoreArithmeticNs3740.IsCompactEventuallyPred → NcardNormAbsStruct → IsPolynomialRingsExistsPred70
def IsPolynomialRingsEqPred1290 : Prop := IsMvpolyPolyValIffPred2 → NcardNormAbsStruct → CoreArithmeticNs1856
def IsComplexAnalyticEqPred90 : Prop := IsMvpolyPolyValIffPred2 → MvpolyPolyMatrixStruct36 → IsFinrankExistsPred106 → IsZetaLseriesExistsPred2 → InjStruct50 → ∀ S, MvpolyPolyAnalyticStruct4 S
def IsPolynomialRingsEqPred384 : Prop := IsConvexMeasureEqPred2 → IsMvpolyPolyValIffPred2 → CoreArithmeticNs3740.IsCompactEventuallyPred → MvpolyPolyIdealStruct6 → IsPolynomialRingsExistsPred364 → IsDiffOnDiffDerivNeZeroPred → IsPolynomialRingsExistsPred436
def IsPolynomialRingsEqPred254 : Prop := IsConvexMeasureEqPred2 → IsMvpolyPolyValIffPred2 → CoreArithmeticNs3740.IsCompactEventuallyPred → MvpolyPolyIdealStruct6 → PolynomialRingsStruct108 → IsDiffOnDiffDetExistsPred → MvpolyPolyMatrixStruct36 → IsTendstoInjExistsPred → IsMvpolyPolyTotDegExistsPred18 → IsMvpolyPolyExpExistsPred12 → IsDiffOnDiffDerivExistsPred → IsPolynomialRingsExistsPred436 → IsDetLogAbsExistsPred
def IsMatrixLinearEqPred862 : Prop := ∀ S, IsMvpolyPolyValIffPred2 → CoreArithmeticNs3740.ArtinGaloisStruct224 → CoreArithmeticNs3740.IsExpNormExistsPred6 → MatrixLinearNs1676.IsLinIndepExistsPred22 → CoreArithmeticNs3740.IsMatrixLinearEqZeroPred24 S → MvpolyPolyAnalyticStruct4 S → IsPolynomialRingsExistsPred70 → IsPolynomialRingsExistsPred436 → IsDetLogAbsExistsPred → CoreArithmeticNs1856 → CoreArithmeticNs3740.IsIdealPrimeExistsPred32 → MatrixLinearNs1676.IdealSubmodulePrimeStruct2 → MatrixLinearNs1676.IsAbsExistsPred218 → IsLogCardExistsPred10 S

end PureShimura.PolynomialRingsNs1568
