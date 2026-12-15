import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10
import Proofs.PolynomialRings.CurveReductionCoeffNatDegPart2
import Proofs.CoreArithmetic.ComplexAnalyticNs108ArtinGaloisFrames
import Proofs.ComplexAnalytic.ComplexAnalyticNs108AbelianHeightsNs314
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def ArtinGaloisNs950 (a : ArtinGaloisFramesNs g) (c : MatrixLinearNs1568 g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def IsCardExistsPred94 (T : Finset (MatrixLinearNs1568 g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : ArtinGaloisFramesNs g, ∃ c ∈ T, ArtinGaloisNs950 a c
def PolynomialRingsNs2324 (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : ArtinGaloisNs1088 g) k η, ArtinGaloisNs846 M k τ → PolynomialRingsNs56 M k τ η →
  ∃ N, MatrixLinearNs1854.CoreArithmeticNs2664 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def ConvexMeasureSitesNs (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, ConvexMeasureCellNs8 g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ IsCardExistsPred94 T) ∧ IsMatrixLinearExistsPred524 g M ∧ PolynomialRingsNs2324 g M
structure CoreArithmeticNs30 (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : MatrixLinearNs1568 g M → Fin m)
abbrev SchemesCurvesNs588 (g M : ℕ) := (Finset (MatrixLinearNs1568 g M) × MatrixLinearNs1568 g M) ⊕ (Finset (MatrixLinearNs1568 g M) × (MatrixLinearNs1568 g M → ℕ) × MatrixLinearNs1568 g M)
def Is {F : Type} [CommRing F] (I : CoreArithmeticNs30 g M m) (X : ℕ) (ξ : Fin m → F) : SchemesCurvesNs588 g M → Prop
  | .inl (T, c₁) => IsCardExistsPred94 T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, IsCardExistsPred94 T ∧ Disjoint T Z) ∧ ∃ b : ArtinGaloisFramesNs g, ∀ c, ArtinGaloisNs950 b c → c ∈ Z ∨ 0 < a c
def ArtinGaloisNs1958 (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (τ τ' : ArtinGaloisNs1088 g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ absDef_314 g ∧ τ' ∈ absDef_314 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = artin_galois_eq_lem_56 M c₀ τ c ∧ ξ (I.u' c) = artin_galois_eq_lem_56 M c₀ τ' c
def subsetEqualIndicator (l : ℕ) (c₀ : MatrixLinearNs1568 g M) (τ : ArtinGaloisNs1088 g) (a : ArtinGaloisFramesNs g) : ℂ := coreArithmeticDef_854 (2 * l) τ a / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀
def PolynomialRingsRingNs (N : ℕ) (a : AbelianHeightsNs14 g ℤ) : Prop := TensorLiouvilleNs68 N a 1 ∨ TensorLiouvilleNs68 N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : PlacedSiteTensor g ℤ) (ω z : F) (U U' : ArtinGaloisFramesNs g → F) (O : ValuationSubring F)
def MatrixLinearNs100 (a : AbelianHeightsNs14 g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def IsArtinGaloisExistsPred496 : Prop := ∃ γ : IsMultiplicativeSpectrumPoint g, PolynomialRingsRingNs 32 γ.1 ∧ MatrixLinearNs100 ω U U' O γ.1
def ArtinGaloisNs2240 (N : AbelianHeightsNs14 g ℤ) : Prop := CoreArithmeticNs1746 l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ CoreArithmeticNs1746 l (complexAnalyticDef_68 N * v - v * complexAnalyticDef_68 N)
def PolynomialRingsNs1906 (a η : ArtinGaloisFramesNs g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def IsAbsExistsPred382 (N : AbelianHeightsNs14 g ℤ) (s : ℤ) (a : ArtinGaloisFramesNs g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * coreArithmeticDef_62 (N *ᵥ a) a) = D * l * b
def CoreArithmeticNs170 : SchemesCurvesNs588 g M → Prop
  | .inl _ => ∃ γ : IsMultiplicativeSpectrumPoint g, PolynomialRingsRingNs 32 γ.1 ∧ MatrixLinearNs100 ω U U' O γ.1 ∧ CoreArithmeticNs1746 l (complexAnalyticDef_70 γ * v - v' * complexAnalyticDef_70 γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ ArtinGaloisNs2240 l v N ∧ ∀ a, ∃ η D k, PolynomialRingsNs1906 l z U O a η D k ∧ IsAbsExistsPred382 l N s a D k
def CoreArithmeticNs3660 : SchemesCurvesNs588 g M → Prop
  | .inl _ => ∀ γ : IsMultiplicativeSpectrumPoint g, PolynomialRingsRingNs 32 γ.1 → MatrixLinearNs100 ω U U' O γ.1 → CoreArithmeticNs1746 l (complexAnalyticDef_70 γ * v - v' * complexAnalyticDef_70 γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ ArtinGaloisNs2240 l v N ∧ ∀ a η D k, PolynomialRingsNs1906 l z U O a η D k → IsAbsExistsPred382 l N s a D k
end
def ArtinGaloisNs1728 (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure GeneralPosition (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : ArtinGaloisFramesNs g → L)
  j : L →+* ℂ
  (τ τ' : ArtinGaloisNs1088 g)
structure GeneralPosition.ConvexMeasureSitesNs2 (G : GeneralPosition g L) (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : ArtinGaloisNs1958 I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = coreArithmeticDef_2886 (2 * l) k
  sys : ∀ a, G.j (G.U a) = subsetEqualIndicator l c₀ G.τ a ∧ G.j (G.U' a) = subsetEqualIndicator l c₀ G.τ' a
def GeneralPosition.IsArtinGaloisEqPred476 (G : GeneralPosition g L) (c₀ : MatrixLinearNs1568 g M) (l : ℕ) (φ : L → ℂ) (τ τ' : ArtinGaloisNs1088 g) : Prop :=
  (∀ k, φ (G.ζ k) = coreArithmeticDef_2886 (2 * l) k) ∧ ∀ a, φ (G.U a) = subsetEqualIndicator l c₀ τ a ∧ φ (G.U' a) = subsetEqualIndicator l c₀ τ' a
def GeneralPosition.K (G : GeneralPosition g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (CoreArithmeticNs98 T) L :=
  IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def tensor_liouville_le_lem_2 {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def mvpoly_poly_coeff_ne_zero_lem {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def IsArtinGaloisPropPred116 (T : Fin (n + 1) → L) (E : IntermediateField (CoreArithmeticNs98 T) L) (ev : mvpolyPolyDef_588 T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure ArtinGaloisNs2300 (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (t : SchemesCurvesNs588 g M) (τ τ' : ArtinGaloisNs1088 g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : mvpolyPolyDef_588 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ArtinGaloisNs80 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, CurveReduction.MatrixLinearNs1270 Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : ArtinGaloisNs1958 I c₀ τ τ' S
  ty : Is I X ξ t
def mvpolyPolyDef_574 (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def mvpolyPolyMvpolyDef_4 (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev MatrixLinearNs1090 (g n m : ℕ) := WittSubspaceNs134 (g + g) (Option (Fin n)) (Fin m)
def lin_indep_iff_of_mvpoly_poly_lem (q : TensorLiouvilleUltraNs (g + g) (Fin m)) : ArtinGaloisNs1088 g := sym (complexAnalyticDef_116 false q.1)
def matrix_linear_iff_of_mvpoly_poly_lem_2 (q : TensorLiouvilleUltraNs (g + g) (Fin m)) : ArtinGaloisNs1088 g := sym (complexAnalyticDef_116 true q.1)
structure CoreArithmeticNs1474 (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (MatrixLinearNs1090 g n m)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g)))
    (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : PolynomialRingsNs10 Y (mvpolyPolyMvpolyDef_4 J)
  deg : J.totalDegree ≤ Y
  polynomial_rings_iff_lem_290 : AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ MatrixLinearNs1428.ArtinGaloisNs2080 (g + g)
  zmod_eq_lem_226 : ∀ γ : Γ, ∀ p ∈ S, lin_indep_iff_of_mvpoly_poly_lem (MatrixLinearNs1428.IsAbsEqPred26 γ.1 p.2) = arithmeticAction (ρ false γ).1 (lin_indep_iff_of_mvpoly_poly_lem p.2) ∧
    matrix_linear_iff_of_mvpoly_poly_lem_2 (MatrixLinearNs1428.IsAbsEqPred26 γ.1 p.2) = arithmeticAction (ρ true γ).1 (matrix_linear_iff_of_mvpoly_poly_lem_2 p.2)
  conn : IsConnected S
  core_arithmetic_eq_lem_17920 : WittSubspaceNs122 S Γ ρ
  four : ∀ γ ∈ Γ, TensorLiouvilleNs68 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ artin_galois_exists_of_submodule_lem g M ∧ TensorLiouvilleNs68 4 (ρ j γ).1 1
  val_fld_2222 : IsCardExistsPred20 Y S Γ
  matrix_linear_nonempty_lem_12 : ∀ p ∈ S, ArtinGaloisNs1958 I c₀ (lin_indep_iff_of_mvpoly_poly_lem p.2) (matrix_linear_iff_of_mvpoly_poly_lem_2 p.2) p.2.2 ∧ ∃ φ : mvpolyPolyDef_588 T →+* ℂ,
    p.1 = mvpolyPolyDef_574 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[CoreArithmeticNs98 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ mvpolyPolyDef_588 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * mvpolyPolyDef_146 T J) ^ k
end

def IsArtinGaloisIffPred76 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ 𝒯, ConvexMeasureCellNs8 g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ IsCardExistsPred94 T
def IsLogHeightDiscrFinrankExistsPred30 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ A B : ℕ, ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) [NumberField k] (c₀ : MatrixLinearNs1568 g M) (y : MatrixLinearNs1568 g M → k),
  ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def IsLogHeightFinrankLogExistsPred2 : Prop := ∀ g M, ConvexMeasureSitesNs g M → ∃ c : ℕ, ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) [NumberField k] (c₀ : MatrixLinearNs1568 g M) (y : MatrixLinearNs1568 g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) →
  IsComplexAnalyticMemPred8 𝔥 τ → SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ ArtinGaloisNs1728 O σ ∧ ∃ c, σ (y c) ≠ y c) →
  ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def IsFinrankPrimeValExistsPred : Prop := ∀ g M m, ConvexMeasureSitesNs g M → ∃ c : ℕ, ∀ (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (t : SchemesCurvesNs588 g M) (τ τ' : ArtinGaloisNs1088 g)
  (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : PlacedSiteTensor g ℤ) (v' : ℕ → PlacedSiteTensor g ℤ) (𝒬 : Finset ℕ),
  ArtinGaloisNs1958 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → CoreArithmeticNs3660 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (subsetEqualIndicator l c₀ τ) (subsetEqualIndicator l c₀ τ') O t) →
  ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def CanonicalHeights : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : CoreArithmeticNs30 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  ConvexMeasurePermNs τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (CoreArithmeticNs1070 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < CoreArithmeticNs1070 ∧ CoreArithmeticNs1070 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → X ^ c < l →
    ∃ (G : GeneralPosition g L) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : mvpolyPolyDef_588 T →+* ℂ) (O : ValuationSubring L), ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ∧
      G.ConvexMeasureSitesNs2 I c₀ l ξ ∧ G.IsArtinGaloisEqPred476 c₀ l (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16) τ τ' ∧ CoreArithmeticNs82 T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ I.z)) < 1 → IsArtinGaloisExistsPred496 (ξ I.ζ) G.U G.U' (mvpoly_poly_coeff_ne_zero_lem O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[CoreArithmeticNs98 T] L), B.card * K ≤ c * Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) ∧ IsSaturated O B ∧
        ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ I.z)) < 1 →
          CoreArithmeticNs170 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (mvpoly_poly_coeff_ne_zero_lem O σ) t → tensor_liouville_le_lem_2 (G.K T ξ) σ ∈ B
end MatrixLinearNs2372.ComplexAnalyticNs108
