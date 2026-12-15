import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.ArtinGalois.UniformPoints2ArtinGaloisStruct370
import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs2372
import Proofs.PolynomialRings.GeneralPositionBounded2Part2

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set GT Module
open UniformBounds (MatrixLinearStruct36 ArtinGaloisStruct382 IsMatrixLinearEqPred320 IsMatrixLinearEqPred1128 ArtinGaloisNs1316 ArtinGaloisNs ArtinGaloisNs1958 ArtinGaloisNs636 IsMvpolyPolyValNeZeroPred MatrixLinearNs1134 WittSubspacePointsNs4 CombinatoricsGraphNs470 ConvexMeasureSitesNs CoreArithmeticNs184 ht IsSubmoduleIffPred18)
open SmoothHypersurfaces.EffectiveForm (LinearRecurrenceNatNs8)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
open PolynomialRingsNs1080.MatrixLinearNs1998
section IsCombinatoricsGraphIffPred16
variable (k : Type) {K ι : Type} (σ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι]
def coreArithmeticDef_830 (ξ : ι → K) : Prop := ∀ q : ι → k, polyIdealPrimeDef k ξ ≤ polyIdealPrimeDef k q → ∃ J : σ → ι, ∀ w : ι → k, (∀ F ∈ polyIdealPrimeDef k ξ, ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0
def CoreArithmeticNs3798 (x : ι → K) : Prop := ∀ b, x b ≠ 0 ∧ coreArithmeticDef_830 k σ fun l => x l / x b
variable {σ} [Fintype σ] [DecidableEq σ]
def SchemesCurvesNs752 (ξ : ι → K) (J : σ → ι) (Δ : K) : Prop := Δ ∈ Algebra.adjoin k (range ξ) ∧ ∀ i ∉ range J, ∃ F ∈ polyIdealPrimeDef k ξ, aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l F) = 0
def IsPolynomialRingsExistsPred180 (O : ValuationSubring K) (y : σ → K) : Prop := (∀ i, y i ∈ O) ∧ ∃ D', ArtinGaloisNs1316 (k := k) y D' ∧ ∀ a, WittSubspacePointsNs4 (D' a) O univ
variable {k} (D : σ → Derivation k K K)
def IsFinrankNeZeroPred10 (s l : ℕ) (x : ι → K) (u : K) : Prop := 0 < l ∧ u ≠ 0 ∧ ArtinGaloisNs636 D l (fun O => (ht x O)⁻¹) u ∧ ∀ b > 0, finrank k (CombinatoricsGraphNs470 D (l * b)) ≤ (s * b) ^ card σ
def IsPolynomialRingsExistsPred208 (c : ℕ) (x : ι → K) : Prop := ∀ m > 0, ∃ g ≠ 0, ArtinGaloisNs636 D m (fun O => ht x O ^ c) g
def polynomialRingsDef_1168 (l : ℕ) (O : ValuationSubring K) (π : K) : Prop := ∀ j, ∀ t ∈ CombinatoricsGraphNs470 D (l * j), ArtinGaloisNs1958 D O (l * j) t (O.valuation π ^ j)
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsPropPred60 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → CoreArithmeticNs3798 k σ x → MatrixLinearNs100 k s x → IsFinrankNeZeroPred10 D s l x u → IsPolynomialRingsExistsPred208 D s x → p k K σ D M x l
def IsSubmodulePropPred4 (p : ∀ (k K σ ι : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι], (σ → Derivation k K K) → (ι → K) → Prop) : Prop :=
  IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), adjoin k (range ξ) = ⊤ → p k K σ ι D ξ

def IsPolynomialRingsEqPred730 : Prop := IsSubmodulePropPred4 fun k _ σ _ _ _ _ _ _ _ _ ξ => Algebra.Smooth k (Algebra.adjoin k (range ξ)) → coreArithmeticDef_830 k σ ξ
def MvpolyPolyMatrixStruct36 : Prop := IsSubmodulePropPred4 fun k _ σ ι _ _ _ _ _ _ _ ξ => IsAlgClosed k → coreArithmeticDef_830 k σ ξ → ∀ O, Over k O → (∀ l, ξ l ∈ O) →
  ∃ (J : σ → ι) (Δ : _), SchemesCurvesNs752 k ξ J Δ ∧ O.valuation Δ = 1 ∧ IsTranscendenceBasis k (ξ ∘ J)
def IsValNePred2 : Prop := IsSubmodulePropPred4 fun k K σ ι _ _ _ _ _ _ _ ξ => ∀ (J : σ → ι) Δ O (u : σ → K) i, SchemesCurvesNs752 k ξ J Δ → IsTranscendenceBasis k (ξ ∘ J) → (∀ l, ξ l ∈ O) → O.valuation Δ = 1 →
  IsMvpolyPolyValNeZeroPred k O u i → (∀ j ≠ i, u j ∈ range ξ) → IsPolynomialRingsExistsPred180 k O (ξ ∘ J)
def IsValExistsPred46 : Prop := IsSubmodulePropPred4 fun k K σ _ _ _ _ _ _ _ _ ξ => ∀ Δ ∈ Algebra.adjoin k (range ξ), ∀ a, let p := fun O : ValuationSubring K => (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O
  (∃ O, Over k O ∧ p O) → ∃ (O : _) (u : σ → K) (i : σ), IsMvpolyPolyValNeZeroPred k O u i ∧ (∀ j ≠ i, u j ∈ range ξ) ∧ p O
def IsMvpolyPolyTotDegIffPred : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ O (y : σ → K), Over k O → IsPolynomialRingsExistsPred180 k O y → IsDerivExistsPred14 D y ≠ 0 ∧ (∀ m g γ, ArtinGaloisNs1958 D O m g γ ↔ O.valuation g ≤ γ * O.valuation (IsDerivExistsPred14 D y) ^ m) ∧
  ∀ π, MatrixLinearNs1134 O π → ∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ p.totalDegree ≤ O.valuation (aeval y p)
def IsPolynomialRingsExistsPred170 : Prop := IsSubmodulePropPred4 fun k _ σ ι _ _ _ _ _ _ D x => IsAlgClosed k → 1 ∈ range x → CoreArithmeticNs3798 k σ x → (∀ O b, MatrixLinearNs1610 k x σ O b → ∃ J : σ → ι, IsPolynomialRingsExistsPred180 k O fun a => x (J a) / x b) ∧
  ∀ m g, (∀ O b, MatrixLinearNs1610 k x σ O b → ArtinGaloisNs1958 D O m g 1) → g ∈ CombinatoricsGraphNs470 D m
def PolynomialRingsNs1156 (b : ℕ) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ (A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ) (Q : Option (Fin (n + 1)) → MvPolynomial (Fin (M + 1)) ℂ)
  (F : Fin (M + 1) → Fin b → MvPolynomial (Fin (M + 1)) ℂ), (∀ i, (A i).totalDegree ≤ b) ∧ (∀ o, (Q o).totalDegree ≤ b) ∧ (∀ c l, (F c l).totalDegree ≤ b) ∧
  let im := fun z c q => eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
  (∃ z q, im z 0 q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0) ∧ (∀ z q, im z 0 q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)) ∧ (∀ z c q, im z c q → ∀ l, eval q (F c l) = 0) ∧
    ∀ c q, (∀ l, eval q (F c l) = 0) → ∃ J : Fin n → Fin (M + 1), ∀ w : Fin (M + 1) → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F c l)) = 0) → w ∘ J = 0 → w = 0
def IsMvpolyPolyIrredExistsPred2 : Prop := ∀ n (P : MvPolynomial (Fin (n + 1)) ℂ), Irreducible P → ∃ b, PolynomialRingsNs1156 b P
def IsMvpolyPolyIrredEqPred : Prop := ∀ (Γ : CoreArithmeticNs2664) b n (P : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ n → CoreArithmeticNs1462 Γ P → PolynomialRingsNs1076 Γ fun a => Irreducible (P a) → PolynomialRingsNs1156 (b a) (P a)
def IsMvpolyPolyIrredExistsPred : Prop := LinearRecurrenceNatNs8 fun s c => ∀ n ≤ s, ∀ P : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → Irreducible P → ∃ b ≤ c, PolynomialRingsNs1156 b P
def IsPolynomialRingsEqPred1448 : Prop := IsMvpolyPolyIrredExistsPred2 → IsMvpolyPolyIrredEqPred → IsMvpolyPolyIrredExistsPred
def MvpolyPolyIdealStruct86 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P, polyIdealPrimeDef ℂ z = Ideal.span {P} → PolynomialRingsNs1156 b P → ∃ M ≤ b, ∃ A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (A i).totalDegree ≤ b) ∧
  let x := fun i => aeval z (A i) / aeval z (A 0); CoreArithmeticNs3798 ℂ (Fin n) x ∧ (∀ i, z i ∈ adjoin ℂ (range x)) ∧ ∃ φ ≠ (0 : K), ∀ O, Over ℂ O → O.valuation φ * ht z O ≤ ht x O ^ b

def TensorLiouvilleNs22 : Prop := LinearRecurrenceNatNs8 fun s a => IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), IsFinrankNeZeroPred10 D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ CombinatoricsGraphNs470 D (l * j), ∀ t' ∈ CombinatoricsGraphNs470 D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def IsPolynomialRingsLtPred112 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := IsDerivExistsPred14 D fun a => x (J a) / x b
  1 ∈ range x → MatrixLinearNs1610 k x σ O b → (IsPolynomialRingsExistsPred180 k O fun a => x (J a) / x b) → MatrixLinearNs1134 O π → ArtinGaloisNs636 D m (fun O => ht x O ^ c) g → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g', ArtinGaloisNs636 D (m + 2) (fun O => ht x O ^ (c + 4 * card σ)) g' ∧ O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def IsValExistsPred6 : Prop := LinearRecurrenceNatNs8 fun s e => IsPolynomialRingsPropPred60 s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, MatrixLinearNs1610 k x σ O b → (IsPolynomialRingsExistsPred180 k O fun a => x (J a) / x b) → MatrixLinearNs1134 O π → polynomialRingsDef_1168 D (l * (2 * s + 1)) O π ∨
  ∃ g, ArtinGaloisNs636 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (IsDerivExistsPred14 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g
def ArtinGaloisStruct224 : Prop := LinearRecurrenceNatNs8 fun s B => IsPolynomialRingsPropPred60 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds.coreArithmeticDef_62 k U = IsSubmoduleIffPred18 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds.coreArithmeticDef_62 k x ^ B
def ArtinGaloisStruct484 : Prop := ∀ s, IsPolynomialRingsPropPred60 s fun k K σ _ _ _ _ _ D _ x l => ∀ j, ∀ f : K, (∀ O b π, MatrixLinearNs1610 k x σ O b → MatrixLinearNs1134 O π → polynomialRingsDef_1168 D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def IsPolynomialRingsLePred174 : Prop := LinearRecurrenceNatNs8 fun s B => IsPolynomialRingsPropPred60 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def IsPolynomialRingsEqPred248 : Prop := IsValExistsPred50 → IsValExistsPred6 → ArtinGaloisStruct224 → ArtinGaloisStruct484 → IsPolynomialRingsLePred174

def CoreArithmeticNs1650 (s B : ℕ) (v : Prop) (k : Type) [Field k] : Prop := ∀ (K : Type) [Field K] [Algebra k K], CoreArithmeticNs184 k K → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D l u, 0 < n → ArtinGaloisNs1316 (k := k) (z ∘ Fin.succ) D →
  adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) → IsFinrankNeZeroPred10 D s l z u → (v → IsPolynomialRingsExistsPred208 D (n + 1) z) → l ≤ B
def IsPolynomialRingsEqPred48 : Prop := LinearRecurrenceNatNs8 fun s B => CoreArithmeticNs1650 s B True ℂ
def IsArtinGaloisIffPred76 : Prop := LinearRecurrenceNatNs8 fun s B => ∀ (k : Type) [Field k] [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs1650 s B False k
def IsPolynomialRingsEqPred1022 : Prop := IsMvpolyPolyIrredExistsPred → MvpolyPolyIdealStruct86 → IsPolynomialRingsLePred174 → IsPolynomialRingsEqPred48
def IsPolynomialRingsNePred2 : Prop := IsMatrixLinearEqPred1128 fun k _ σ _ _ _ _ _ z D => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → ∀ l > 0, CombinatoricsGraphNs470 D l ≠ ⊥ → IsPolynomialRingsExistsPred208 D (card σ + 1) z
def IsPolynomialRingsEqPred352 : Prop := IsPolynomialRingsNePred2 → IsPolynomialRingsEqPred48 → IsArtinGaloisIffPred76
def MatrixLinearNs2814 (n m : ℕ) : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k K → Algebra.trdeg k K = n → GeneralType k K → ConvexMeasureSitesNs k K m
def IsFinrankComputableExistsPred2 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, MatrixLinearNs2814 d m) → IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k K → GeneralType k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (CombinatoricsGraphNs470 D w) → ∃ l > 0, l ≤ C n m * μ ∧ ConvexMeasureSitesNs k K l
def AnalyticZeroFree : Prop := ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n, ∀ m > 0, (∀ d < n, MatrixLinearNs2814 d m) → 0 < f n m ∧ MatrixLinearNs2814 n (f n m)
def IsPolynomialRingsEqPred56 : Prop := IsFinrankComputableExistsPred2 → IsArtinGaloisIffPred76 → AnalyticZeroFree
def CoreArithmeticNs2850 : Prop := LinearRecurrenceNatNs8 fun n m => 0 < m ∧ MatrixLinearStruct36 fun k K _ _ _ => CoreArithmeticNs184 k K → Algebra.trdeg k K ≤ n → GeneralType k K → ConvexMeasureSitesNs k K m
def IsMatrixLinearEqPred1588 : Prop := AnalyticZeroFree → CoreArithmeticNs2850
def PolynomialRingsNs1370 : Prop := CoreArithmeticNs2850 → IsNcardAbsLePred36 → PolynomialRingsNs4 → GeneralPosition.MeasurableExpAbsStruct
def ArtinGaloisNs1886 : Prop := CoreArithmeticNs2850 → IsPolynomialRingsEqPred2 → PolynomialRingsNs12 → Count2 → GeneralPosition.PointBounds
def normSumDef_14 : Prop := CoreArithmeticNs2850 → Hyperbolic → IsCoeffNeZeroPred → CoreArithmeticNs2644 → GeneralPosition.Heights
theorem artinGaloisDef_40 (tb : IsValExistsPred50) (artinGaloisDef_1432 : IsValExistsPred6) (emb : ArtinGaloisStruct224) (fix : ArtinGaloisStruct484) (co : IsPolynomialRingsEqPred248) (rc : IsMvpolyPolyIrredExistsPred2) (polynomial_rings_eq_lem_3886 : IsMvpolyPolyIrredEqPred) (matrixLinearDef_666 : IsPolynomialRingsEqPred1448) (combinatoricsGraphDef_88 : MvpolyPolyIdealStruct86) (lc : IsPolynomialRingsEqPred1022) (matrixDef_726 : IsPolynomialRingsNePred2) (lq : IsPolynomialRingsEqPred352) (cl : IsFinrankComputableExistsPred2) (st : IsPolynomialRingsEqPred56)
    (le : IsMatrixLinearEqPred1588) : CoreArithmeticNs2850 := le (st cl (lq matrixDef_726 (lc (matrixLinearDef_666 rc polynomial_rings_eq_lem_3886) combinatoricsGraphDef_88 (co tb artinGaloisDef_1432 emb fix))))
end UniformPoints2
