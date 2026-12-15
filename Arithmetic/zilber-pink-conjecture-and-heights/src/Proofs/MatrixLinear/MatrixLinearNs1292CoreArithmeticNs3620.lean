import Proofs.MatrixLinear.MatrixLinearNs1292LinearRecurrenceNs94

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimura Matrix Finset
open PureShimura.MatrixLinearNs1342 hiding CoreArithmeticNs3798 ArtinGaloisNs842 IsMatrixLinearEqPred912 CoreArithmeticNs2402
open PureShimura.Top (CoreArithmeticNs2402)
open PureShimura.W (coreArithmeticDef_224)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 ConvexMeasureCellNs6)
section
variable (R : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (E : CoreArithmeticNs2402) (h : ι → ℂ) (ν : LinearRecurrenceNs94 → ι → ℤ) (𝔪 h_submodule_hyp_14 h_submodule_hyp_28 : Submodule ℂ (CombinatoricsGraphNs978 ι))
def CoreArithmeticNs3620 : Prop := ∃ (k : ℕ) (B : MatrixLinearNs942 k) (e : Fin k → CombinatoricsGraphNs978 ι) (c : Fin k → ℂ) (μ : LinearRecurrenceNs94 → Fin k → ℤ), (∀ i, CoreArithmeticNs3798 R (e i)) ∧ 2 ≤ k ∧ Bᵀ = B ∧
  B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
  (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ IsMatrixMemPred10 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
    (∀ σ, e i * matrix_linear_le_lem_12 (ν σ) - matrix_linear_le_lem_12 (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
      (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
  IsLeast {W : Submodule ℂ (CombinatoricsGraphNs978 ι) | (∀ X ∈ W, AbelianHeightsNs16 X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} h_submodule_hyp_14
def IsMvpolyPolyMatrixExistsPred136 (U U' : Finset ι) : Prop := CoreArithmeticNs1252 h ν h_submodule_hyp_14 h_submodule_hyp_28 U U' ∧ ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), (∀ p q, MatrixLinearNs466 R (Ψ p q)) ∧
  let G := fun g : CombinatoricsGraphNs978 ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
  G 1 = 1 ∧ ∀ g : CombinatoricsGraphNs978 ι, g * (1 - idealSumDef U') = 1 - idealSumDef U' → (∀ C, CoreArithmeticNs782 h_submodule_hyp_28 C → idealSumDef U' * C * idealSumDef U' * g = g * (idealSumDef U' * C * idealSumDef U')) →
    g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * idealSumDef U' = g * idealSumDef U' ∧
      (∀ C, CoreArithmeticNs782 h_submodule_hyp_28 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (CombinatoricsGraphNs978 ι), (∀ X ∈ h_submodule_hyp_28, AbelianHeightsNs16 X W) → ∃ G', G' * G g = 1 ∧
        ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
def PolynomialRingsNs1156 (D : PolynomialRingsNs280) (J : IsPolynomialRingsEqPred490 D.n ℝ) (ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι) : Prop :=
  ArtinGaloisNs818 D R ∧ LinearRecurrenceNs128 R J ∧ PolynomialRingsNs90 R E ∧ Fintype.card ι ≤ R ∧ ∀ k, CoreArithmeticNs3798 R (ρ (Pi.single k 1))
end
variable (F : Sc)
def IsMvpolyPolyTotDegExistsPred44 : Prop := IsPolynomialRingsPropPred60 fun {r} A 𝓜 _ s E h ν 𝔪 => ∀ R, ContainsSpecialLinear R → r ≤ R → #s ≤ F R ∧ (∀ p ∈ s, ∀ i, |p i| ≤ F R) ∧
  ∀ I I' β, CoreArithmeticNs3552 A 𝓜 I I' β → ∀ i, CoreArithmeticNs3620 R E h ν (𝔪 (I' i))
def IsMatrixLinearExistsPred534 : Prop := IsPolynomialRingsPropPred60 fun A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, ContainsSpecialLinear R → #s ≤ R → LinearRecurrenceNs128 R h → CoreArithmeticNs3552 A 𝓜 I I' β → ∃ K K', CoreArithmeticNs3798 (F R) K ∧ CoreArithmeticNs3798 (F R) K' ∧
  (∀ I₁, I ⊆ I₁ → IsPolynomialRingsEqZeroPred E h ν (𝔪 I₁) K K') ∧ (∀ C, CoreArithmeticNs782 (𝔪 I) C → C * K = K * C) ∧ zmodDef_386 ν (𝔪 I) (fun i => CoreArithmeticNs3786 s (I' i) (π i)) K K' ∧
  ∀ col, IsPolynomialRingsExistsPred124 A 𝓜 ϖ s col I' β π → MatrixLinearNs1342.ArtinGaloisNs842 (fun i => CoreArithmeticNs3786 s (I' i) (π i)) K'
def IsSubmoduleAbsExistsPred60 : Prop := IsPolynomialRingsPropPred60 fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ R I' π n (g : Fin n → _), ContainsSpecialLinear R → #s ≤ R → n ≤ R → CoreArithmeticNs812 A 𝓜 ϖ s I' π g → IsTensorLiouvilleEqPred A (univ.image g) →
  ∃ U', IsMvpolyPolyMatrixExistsPred136 (F R) h ν (𝔪 I') (𝔪 (univ.image g)) (CoreArithmeticNs3786 s I' π) U'
def IsMatrixLinearExistsPred108 : Prop := ∀ (D : PolynomialRingsNs280) R J E r A (P : Lie.MatrixLinearNs946 D.L J E (r := r) A ⊤) ϖ (s : Finset (IsMvpolyPolyEqPred104 r)) col (n : LinearRecurrenceNs94 → ℤ), ArtinGaloisNs818 D R → IsMultiplicativeSpectrumPoint R P → #s ≤ R →
  (∀ p ∈ s, ∀ i, |p i| ≤ (R : ℕ)) → (∀ σ, |n σ| ≤ R) → J ∈ D.X → Lie.CombinatoricsGraphNs366 E → P.Full → MatrixLinearNs2862 A ϖ s col →
  (∀ σ τ : LinearRecurrenceNs94, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ, ∃ m ≤ F R, ∃ β ϱ ψ a z,
    MatrixLinearNs1644 (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (complexAnalyticDef_6 A ϖ s col univ) ρ β ϱ ψ a z n ∧ PolynomialRingsNs1156 (F R) E D J ρ ∧
      (LinearRecurrenceNs128 (F R) fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧ CoreArithmeticNs3798 (F R) β ∧ MatrixLinearNs1734 (F R) ψ ∧ MatrixLinearNs1734 (F R) a ∧ CoreArithmeticNs3798 (F R) z
def SubmoduleMatrixStruct : Prop := (IsArtinGaloisLePred52 fun D J E _ _ _ _ _ _ ρ => ∀ R U t, PolynomialRingsNs1156 R E D J ρ → MatrixLinearNs2008 ρ (absMeasurableDef U) t → MatrixLinearNs1734 (F R) t) ∧
  IsPolynomialRingsPropPred24 fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ => ∀ R X c, ContainsSpecialLinear R → Fintype.card ι ≤ R → m ≤ R → CoreArithmeticNs3798 R β → CoreArithmeticNs3798 R X → ArtinGaloisNs3170 β X c → MatrixLinearNs1734 (F R) c
def MatrixLinearNs1958 : Prop := IsArtinGaloisLePred52 fun D J E _ _ _ h ν 𝔪 ρ => ∀ R h_submodule_hyp_14 U t, PolynomialRingsNs1156 R E D J ρ → MatrixLinearNs1342.ConvexMeasureSitesNs E h ν 𝔪 h_submodule_hyp_14 U → CoreArithmeticNs3620 R E h ν h_submodule_hyp_14 → MatrixLinearNs2008 ρ (absMeasurableDef U) t → D.MatrixLinearNs62 D t →
  coreArithmeticDef_224 t J = J → CoreArithmeticNs3740.ContainsSpecialLinear D → ∃ H φ c J', ArtinGaloisNs1778 (F R) D t H φ c ∧ coreArithmeticDef_224 φ J' + c = J ∧ CoreArithmeticNs3740.ContainsSpecialLinear H ∧ ArtinGaloisNs1596 (F R) H ∧
    ArtinGaloisNs912 H J' E h ν h_submodule_hyp_14 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) ∧ PolynomialRingsNs1156 (F R) E H J' (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin)
def MatrixStruct62 : Prop := IsPolynomialRingsPropPred24 fun D J E ι _ _ h ν _ ρ m β ϱ ψ a _ _ => ∀ R (H H' : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' val_fld_1388 h_submodule_hyp_14 h_submodule_hyp_28 U U' e, ContainsSpecialLinear R → Fintype.card ι ≤ R → m ≤ R → CoreArithmeticNs3798 R β →
  ArtinGaloisNs912 H J' E h ν h_submodule_hyp_14 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) → ArtinGaloisNs912 H' val_fld_1388 E h ν h_submodule_hyp_28 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ').mulVecLin) → IsMvpolyPolyMatrixExistsPred136 R h ν h_submodule_hyp_14 h_submodule_hyp_28 U U' → ArtinGaloisNs3170 β (idealSumDef U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ ConvexMeasureCellNs6 ϱ a φ, b * polynomial_rings_eq_of_matrix_lem_166 e' = polynomial_rings_eq_of_matrix_lem_166 e' * b) ∧ ArtinGaloisNs2990 (F R) ϱ ψ a J φ' e'
def IsMatrixLinearEqPred1352 : Prop := ∀ F, PolynomialRingsNs712 F → ArtinGaloisNs2522 F → PolynomialRingsStruct36 F → IsMvpolyPolyTotDegExistsPred44 F → IsMatrixLinearExistsPred534 F → IsSubmoduleAbsExistsPred60 F → IsMatrixLinearExistsPred108 F → SubmoduleMatrixStruct F → MatrixLinearNs1958 F → MatrixStruct62 F → IsMatrixLinearExistsPred224 (IsCombinatoricsGraphLePred60 F)
end PureShimuraBounds.MatrixLinearNs1292
