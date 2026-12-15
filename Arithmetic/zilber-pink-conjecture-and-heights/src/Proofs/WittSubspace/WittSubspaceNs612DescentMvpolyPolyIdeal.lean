import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt
import Proofs.WittSubspace.CoreArithmeticNs174MvpolyPolyPred184
import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime
import Proofs.WittSubspace.ArtinGaloisNs60Frames2
import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186
import Proofs.CoreArithmetic.AllDegreesFormFinrankLog14
import Proofs.CoreArithmetic.AllDegreesFormLogExistsPred58

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open MvPolynomial NumberField Module Height Arithmetic2.V WittSubspaceNs70
open AbcStatement (ht)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.V.CoreArithmeticNs174 (WittSubspaceNs76 IsMvpolyPolyPropPred184)
open Arithmetic2.V.ArtinGaloisNs60 (Frames2 tensorLiouvilleDef_6 IsMvpolyPolyPropPred186 MvpolyPolyIdealStruct56 Dominates)

def mvpolyPolyIdealDef_30 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + discrFinrankLogDef_4 F

def IsInfPlaceFinPlaceMvpolyExistsPred {γ σ ν ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    mvpolyPolyIdealDef_30 B F ≤ ρ * J → MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → abelianHeightsDef_36 c t 𝒜.D ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝒜.W = 0 → (∀ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (mvpolyPolyDef_1352 c t ϑ (𝒜.z (b w) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (mvpolyPolyDef_1352 c t ϑ (𝒜.z (a v) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ infPlaceFinPlaceDef_2 (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) a b →
    IsMvpolyPolyExistsPred246 e (r * J) fun l => t (.inl l)

def IsMvpolyPolyIdealLtPred2 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.ArtinGaloisNs90 I → 𝒜.SchemesCurvesNs68 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, IsInfPlaceFinPlaceMvpolyExistsPred 𝒜 I e δ C

def ArtinGaloisNs3092 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ logHeightFinrankDef_2 u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * finrankLogDef_14 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def InfPlaceFinrankLogStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * finrankLogDef_14 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def CoreArithmeticNs3694 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → WittSubspaceNs76 Φ B s) (b' : FinitePlace F → WittSubspaceNs76 Φ B s),
      (∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * finrankLogDef_14 F) ∧
      (∀ w, (a' w).MatrixLinearNs106 l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).MatrixLinearNs106 l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * infPlaceFinPlaceDef_4 (fun β => (v (𝓜.absDef_232 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * (3 * (∑ f, logHeight₁ (v f)) / A + 3 * finrank ℚ F) ≤
        infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a' b'

def IsMvpolyPolyIdealExistsPred14 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (WittSubspaceNs76 Φ B s)) (l D p₀ : ℕ) (C' : ℝ), 𝒞.Finite → IsMvpolyPolyPropPred184 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → WittSubspaceNs76 Φ B s) (b : FinitePlace F → WittSubspaceNs76 Φ B s),
      mvpolyPolyIdealDef_30 B' F ≤ ρ * J → MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 →
      (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a b → IsMvpolyPolyExistsPred246 e (r * J) t

def IsMvpolyPolyIdealExistsPred94 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), mvpolyPolyIdealDef_30 B' F ≤ ρ * J →
      MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 → (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ infPlaceFinPlaceDef_4 (fun β => (v (𝓜.absDef_232 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        IsMvpolyPolyExistsPred246 e (r * J) t

def PolynomialRingsNs52 : Prop := ∀ (X : PolynomialRingsNs44), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → mvpolyPolyIdealDef_30 B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
        IsMvpolyPolyExistsPred246 e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : AbcStatement.Pair} (𝒰 : Frames2 P)
def IsMvpolyPolyLogHeightExistsPred58 (ε ρ : ℝ) (B : ℕ) {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) : Prop :=
  mvpolyPolyIdealDef_30 B F ≤ ρ * tensorLiouvilleDef_6 P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
def IsMvpolyPolyPropPred160 (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ) : Prop :=
  ∃ G : Finset P.K, ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (c : γ → F),
    (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * tensorLiouvilleDef_6 P z) → IsMvpolyPolyPropPred186 I h c (fun i => z.val (𝒰.gen i)) →
    ¬ IsMvpolyPolyLogHeightExistsPred58 𝒰 ε ρ B z
def MvpolyPolyIdealStruct78 (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ),
    MvpolyPolyIdealStruct56 I h s → IsMvpolyPolyPropPred160 𝒰 ε I h
end Descent

def IsFinrankExistsPred40 : Prop := ∀ (P : AbcStatement.Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : PolynomialRingsNs44) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (z₀ : CoreArithmeticNs62 P.K F) (z : CoreArithmeticNs62 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * tensorLiouvilleDef_6 P z₀) → IsMvpolyPolyLogHeightExistsPred58 𝒰 ε ρ B z₀ →
          IsMvpolyPolyExistsPred246 e (η * tensorLiouvilleDef_6 P z₀) fun i => z.val (X.T i)
def IsMvpolyPolyIdealExistsPred66 : Prop := ∀ (P : AbcStatement.Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  MvpolyPolyIdealStruct78 𝒰 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ), I.IsPrime → Dominates I 𝒰.gen → h ∉ I → MvpolyPolyIdealStruct56 I h (s + 1) →
      ∃ h' ∉ I, IsMvpolyPolyPropPred160 𝒰 ε I h'
def IsWittSubspaceEqPred874 : Prop := ∀ (P : AbcStatement.Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, MvpolyPolyIdealStruct78 𝒰 ε s
def IsLogHeightDiscrFinrankExistsPred12 : Prop := ∀ (P : AbcStatement.Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.matrixDetDef_90 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (B' : ℕ), ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * artinGaloisDef_10 B' F

def WittSubspaceStruct50 : Prop := ∀ (F : Type) [Field F] [NumberField F], mvpolyPolyIdealDef_30 1 F = finrankLogDef_14 F ∧
  ∀ B : ℕ, 1 ≤ mvpolyPolyIdealDef_30 B F ∧ artinGaloisDef_10 B F = B * mvpolyPolyIdealDef_30 B F ∧ ∀ B', B ≤ B' → mvpolyPolyIdealDef_30 B F ≤ mvpolyPolyIdealDef_30 B' F
def IsMonoNeZeroPred : Prop := CombinatoricsGraphNs30.CombinatoricsGraphNs178 → CombinatoricsGraphNs30.WittSubspaceNs28 → CombinatoricsGraphNs30.IsWittMvpolyPolyExistsPred12 → IsMvpolyPolyIdealLtPred2 (· = 1) →
  IsMvpolyPolyIdealLtPred2 fun _ => True
def WittSubspaceNs490 : Prop := InfPlaceIdealNormIdealStruct10 → ArtinGaloisNs3092
def WittSubspaceNs380 : Prop := InfPlaceIdealNormIdealStruct18 → InfPlaceFinrankLogStruct2
def IsWittSubspaceEqPred786 : Prop := CoreArithmeticNs174.InfPlaceFinPlaceLogHeightStruct → CoreArithmeticNs174.FinPlaceIdealNormIdealStruct6 → CoreArithmeticNs174.LogStruct26 → ArtinGaloisNs3092 → InfPlaceFinrankLogStruct2 →
  CoreArithmeticNs3694
def IsWittSubspaceEqPred682 : Prop := WittSubspaceStruct50 → WittSubspaceNs48.WittMvpolyPolyStruct24 → CoreArithmeticNs174.WittSubspaceEvalNs10 → CoreArithmeticNs174.InfPlaceFinPlaceLogHeightStruct →
  (IsMvpolyPolyIdealLtPred2 fun _ => True) → IsMvpolyPolyIdealExistsPred14
def IsWittSubspaceEqPred474 : Prop := WittSubspaceStruct50 → CoreArithmeticNs174.MvpolyPolyIdealStruct122 → IsMvpolyPolyIdealExistsPred14 → CoreArithmeticNs174.AbsStruct90 → CoreArithmeticNs3694 → IsMvpolyPolyIdealExistsPred94
def IsWittSubspaceEqPred266 : Prop := WittSubspaceStruct50 → ArtinGaloisNs3096.IsConvexMeasureExistsPred10 → IsMvpolyPolyIdealExistsPred94 → PolynomialRingsNs52
def IsWittSubspaceEqPred982 : Prop := WittSubspaceStruct50 → ArtinGaloisNs60.SumStruct46 → ArtinGaloisNs60.WittSubspaceNs512 → ArtinGaloisNs60.IsFinrankExistsPred114 →
  CoreArithmeticNs220 → PolynomialRingsNs52 → IsFinrankExistsPred40
def IsWittSubspaceEqPred606 : Prop := WittSubspaceStruct50 → ArtinGaloisNs60.MvpolyPolyStruct220 → ArtinGaloisNs60.MvpolyPolyStruct68 →
  ArtinGaloisNs60.WittSubspaceStruct96 → ArtinGaloisNs60.PolynomialRingsNs1698 → IsFinrankExistsPred40 → IsMvpolyPolyIdealExistsPred66
def IsWittSubspaceEqPred374 : Prop := WittSubspaceStruct50 → IsMvpolyPolyIdealExistsPred66 → IsWittSubspaceEqPred874
def IsWittSubspaceEqPred776 : Prop := WittSubspaceStruct50 → ArtinGaloisNs60.SumStruct46 → ArtinGaloisNs60.WittSubspaceNs512 → ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → IsWittSubspaceEqPred874 →
  IsLogHeightDiscrFinrankExistsPred12
def IsWittSubspaceEqPred478 : Prop := FinrankLogStruct6 → WittSubspaceNs1084.MatrixLinearNs736 → WittSubspaceNs1084.IsInfPlaceExistsPred → WittSubspaceNs1084.CombinatoricsGraphNs824 →
  WittSubspaceNs1084.IsFinrankAbsSumExistsPred2 → IsLogHeightDiscrFinrankExistsPred12 → IsLogExistsPred58
def CoreArithmeticNs350 : Prop := IsDiscrLogAbsLePred → IsLogExistsPred58 → IsCoreArithmeticExistsPred522

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
