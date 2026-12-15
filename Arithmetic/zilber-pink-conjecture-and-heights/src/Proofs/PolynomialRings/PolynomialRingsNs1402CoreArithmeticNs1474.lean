import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 deriv_eq_zero_lem coreArithmeticDef_224 artin_galois_iff_lem_86)
open CoreArithmeticNs3740 (CoreArithmeticStepNs2 ConvexMeasureCellNs8 Span)
open MatrixLinearNs826 (CoreArithmeticNs3204 CoreArithmeticNs812 ComplexAnalyticNs18 PolynomialRingsNs2040 IsSubmoduleEqZeroPred6 WittSubspaceNs134 polynomialRingsDef_184 IsMatrixLinearEventuallyPred26)
variable (F : ℕ → ℕ)

def CoreArithmeticNs1474 (D : PolynomialRingsNs280) (b : ℕ) : Prop := ∃ g ≤ b, ∃ m ≤ b, ∃ c : MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m,
  (∀ i, MatrixLinearNs1734 b (c.ρ i)) ∧ (∀ i, MatrixLinearNs1734 b (c.z i)) ∧ ∀ i, PolynomialRingsNs410 b (c.t i)
def IsPolynomialRingsExistsPred186 : Prop := ∀ D R, ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred D → CoreArithmeticNs1474 D (F R) ∨
  ∃ D' ι, ArtinGaloisNs818 D' (F R) ∧ IsPolynomialRingsNeZeroPred D' ∧ MatrixLinearNs1734 (F R) ι ∧ IsMatrixPrimeNormExistsPred4 D D' ι (F R) (F R) ∧ ArtinGaloisNs1780 F D' (F R)
def IsPolynomialRingsEqPred606 : Prop := ∀ D R, ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred D → CoreArithmeticNs1474 D R → CoreArithmeticNs886 F D R

def IsPolynomialRingsEqPred1012 : Prop := ∀ D R e, ArtinGaloisNs818 D R → IsSubmoduleEqZeroPred6 D e → ∀ i j, PolynomialRingsNs410 (F R) (e i j)
def IsPolynomialRingsEventuallyPred24 : Prop := ∀ (D : PolynomialRingsNs280) α u a, ∀ c ∈ D.X, ArtinGaloisNs2082 D c α → IsMatrixLinearEventuallyPred26 D u c → u c ≠ 0 → (∀ᶠ x in 𝓝[D.X] c, u (coreArithmeticDef_224 α x) = a * u x) →
  ∀ᶠ x in 𝓝[D.X] c, u x = u c
def IsSubmoduleAbsExistsPred60 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → ComplexAnalyticNs18 M k θ → ∀ x ∈ D.X,
  Function.Injective (fderiv ℂ (fun p i => K.hat k (θ · i) p) (1, K.cd x)) ∧ (∃ O ∈ 𝓝[D.X] x, ∀ a ∈ O, ∀ b ∈ O, ConvexMeasureNs1122 (θ a) (θ b) → a = b) ∧
  ∀ x' ∈ D.X, ∀ θ' : _ → Fin r → ℂ, (∀ i, IsMatrixLinearEventuallyPred26 D (θ' · i) x') → ConvexMeasureNs1122 (θ x) (θ' x') →
    (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ y ∈ D.X, eval (θ y) P = 0) → ∀ᶠ y in 𝓝[D.X] x', eval (θ' y) P = 0) →
    ∃ (ψ : _ → IsPolynomialRingsEqPred490 D.n ℝ) (J : _ → ℂ), ψ x' = x ∧ IsMatrixLinearEventuallyPred26 D J x' ∧ (∀ i, IsMatrixLinearEventuallyPred26 D (fun y => K.cd (ψ y) i) x') ∧ ∀ᶠ y in 𝓝[D.X] x', ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
def IsCardLePred126 : Prop := IsPolynomialRingsPropPred24 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j (κ : Type) [Fintype κ] (f : _ → κ → ℂ), ConvexMeasureSitesNs M B →
  w + r + j + Fintype.card κ ≤ B → SchemesCurvesStruct258 D M w η → Val F D B η → (∀ i, D.ArtinGaloisNs1316 M (w * j) (f · i)) → AbelianHeightsNs490 D (w * j) f → Val F D B f →
    CoreArithmeticNs1462 D (PolynomialRingsNs410 (F^[9] B)) j η f
def IsPolynomialRingsExistsPred286 : Prop := IsPolynomialRingsPropPred24 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ), ConvexMeasureSitesNs M B → w + r ≤ B → SchemesCurvesStruct258 D M w η → Val F D B η → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
  ∃ A : Matrix (Fin r) (Fin r) ℂ, (∀ i j, PolynomialRingsNs410 (F^[9] B) (A i j)) ∧ ∀ y ∈ D.X, ∀ i, CombinatoricsGraphNs1064.idealIdealDef D γ w (η · i) y = (A *ᵥ η y) i
def ArtinGaloisNs2372 (D : PolynomialRingsNs280) (M w : ℕ) {r : ℕ} (η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop := ComplexAnalyticNs18 M w η ∧ ‖η D.y₀‖ = 1
def IsPolynomialRingsEqPred1620 : Prop := IsPolynomialRingsPropPred24 F fun D R => ConvexMeasureNs74 F D (SchemesCurvesStruct258 D) R → ConvexMeasureNs74 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) D (ArtinGaloisNs2372 D) R

def IsSumEqPred50 : Prop := ∀ (H D : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), IsPolynomialRingsNeZeroPred H → (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) →
  ∃ q : ℚ, φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ
def CoreArithmeticNs452 : Prop := ∀ (H D : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) z M R, ArtinGaloisNs818 H R → ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred H → ConvexMeasureSitesNs M R → MatrixLinearNs1734 R φ → IsArtinGaloisEqPred1018 ℝ R z →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → ad D.L ℝ z * submoduleMatrixMatrixDef_2 φ = 0 → submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z ∈ D.X → ∃ Γ, ConvexMeasureCellNs8 H Γ (F R) ∧
    ∀ γ ∈ Γ, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, submoduleDef_162 γ' * φ = φ * submoduleDef_162 γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → submoduleDef_162 γ' *ᵥ t = t
def IsPolynomialRingsExistsPred444 : Prop := IsPolynomialRingsPropPred60 fun D D' α z M' R => ∃ Γ q k, ConvexMeasureCellNs8 D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ G, D.ComplexAnalyticNs154 G ∧
  (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.ArtinGaloisNs1316 M' (q * w) f → CoreArithmeticStepNs2 D Γ 1 (k * w) fun y => G y ^ w * f (submoduleMatrixMatrixDef_2 α *ᵥ y + z)
def IsPolynomialRingsEqPred146 : Prop := CoreArithmeticNs3728 F → CoreArithmeticNs452 F → (∀ D R, ArtinGaloisNs818 D R → ConvexMeasureNs74 F D (ArtinGaloisNs2372 D) R) → IsPolynomialRingsExistsPred444 (IsCombinatoricsGraphLePred60 F)
def IsDiffAbsExistsPred : Prop := IsPolynomialRingsPropPred24 F fun D R => ∀ B ≥ R, ∀ M w r (θ : _ → Fin r → ℂ), ConvexMeasureSitesNs M B → w + r ≤ B → ComplexAnalyticNs18 M w θ → Val F D B θ →
  IsArtinGaloisEqPred1512 (F^[9] B) fun p => ∃ y ∈ D.X, ConvexMeasureNs1122 (θ y) p
def IsPolynomialRingsLePred40 : Prop := IsPolynomialRingsExistsPred444 F → IsDiffAbsExistsPred F → IsPolynomialRingsPropPred60 fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), CoreArithmeticNs842 F D R → ConvexMeasureSitesNs M R →
  w + r + w' + r' ≤ R → ComplexAnalyticNs18 M w θ → ComplexAnalyticNs18 M' w' θ' → Val F D R θ → Val F D' R θ' → IsArtinGaloisEqPred1512 (IsCombinatoricsGraphLePred60 F R) (IsPolynomialRingsExistsPred280 D.X θ fun y => θ' (submoduleMatrixMatrixDef_2 α *ᵥ y + z))

def IsExpExistsPred2 : Prop := MatrixLinearNs826.IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), ∀ c ∈ D.X, ArtinGaloisNs2082 D c α → IsSubmoduleEqZeroPred6 D e → 0 < N →
  3 ∣ N → ComplexAnalyticNs18 N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (c i) = c i) → ConvexMeasureNs1122 (σ ∘ η c) (η c) → IsArtinGaloisExistsPred446 σ η →
  CoreArithmeticNs1462 D (fun z => σ z = z) 1 η (prodDef_104 D a θ) → CoreArithmeticNs1462 D (fun z => σ z = z) 1 η (prodDef_104 D a (polynomialRingsDef_184 D α k θ)) →
    WittSubspaceNs134 σ fun d => K.CombinatoricsGraphNs80 d k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.CombinatoricsGraphNs80 d (k * a) η (t • η)
def IsPolynomialRingsEqPred586 : Prop := IsPolynomialRingsPropPred24 F fun D R => ConvexMeasureNs74 F D (ArtinGaloisNs2372 D) R → ∀ K Y, CoreArithmeticNs3798 F Y R → ∀ B ≥ R, ∀ N, ConvexMeasureSitesNs N B → ∀ σ, SchemesCurvesNs450 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F) B) σ →
  WittSubspaceNs134 σ (ArtinGaloisNs636 (D := D) K Y N)
def CardNcardAbsStruct2 : Prop := ∀ D R, ArtinGaloisNs818 D R → CoreArithmeticNs842 F D R ∧ ConvexMeasureNs74 F D (ArtinGaloisNs2372 D) R
def IsPolynomialRingsEqPred1590 : Prop := PolynomialRingsNs712 F → IsPolynomialRingsExistsPred186 F → IsPolynomialRingsEqPred606 F → IsArtinGaloisEqPred2226 F → CoreArithmeticNs1074 F → CoreArithmeticNs3728 F → IsArtinGaloisExistsPred504 F →
  (∀ G, PolynomialRingsNs712 G → (CoreArithmeticNs1074 G → IsMatrixDetCardExistsPred G) ∧ (IsArtinGaloisExistsPred504 G → WittSubspaceStruct140 G) ∧ IsArtinGaloisExistsPred568 G ∧ IsMatrixLePred6 G ∧ IsPolynomialRingsEqPred1620 G) → CardNcardAbsStruct2 (IsCombinatoricsGraphLePred60^[9] F)
def IsArtinGaloisEqPred972 : Prop := PolynomialRingsNs712 F → MatrixLinearNs826.IsComplexAnalyticEqPred288 → MatrixLinearNs826.IsPolynomialRingsEqPred1016 → CardNcardAbsStruct2 F → CoreArithmeticNs3728 F → CoreArithmeticNs452 F →
  (∀ G, PolynomialRingsNs712 G → IsPolynomialRingsEqPred146 G ∧ IsDiffAbsExistsPred G ∧ IsPolynomialRingsLePred40 G ∧ IsPolynomialRingsEqPred586 G ∧ IsAbelianHeightsEqPred958 G) → IsMatrixLinearExistsPred516 (IsCombinatoricsGraphLePred60^[9] F)

end PureShimuraBounds.PolynomialRingsNs1402
