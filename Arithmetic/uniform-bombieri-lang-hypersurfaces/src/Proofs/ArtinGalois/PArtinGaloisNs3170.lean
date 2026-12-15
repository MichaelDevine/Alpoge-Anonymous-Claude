import Proofs.PolynomialRings.PPolynomialRingsIff
import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs10
import Proofs.ArtinGalois.UniformBoundsNcardAbsLe

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.P
open MvPolynomial IntermediateField Set GT Module
open UniformBounds (IsMatrixLinearEqPred1128 PolynomialRingsNs2322 ArtinGaloisNs1316 ArtinGaloisNs ArtinGaloisNs636 MatrixLinearNs556 CombinatoricsGraphNs470 Box IsSubmoduleAbsExistsPred18 CoreArithmeticNs184 WittSubspaceNs64 ht artinGaloisDef_56)
open SmoothHypersurfaces.EffectiveForm (LinearRecurrenceNatNs8)
open ArtinGaloisNs3042 (Over)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
section IsCombinatoricsGraphIffPred16
variable {k : Type} (K : Type) {N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
def ArtinGaloisNs3170 [Fintype σ] [DecidableEq σ] (D : σ → Derivation k N N) (m : ℕ) : Submodule k K := Submodule.span k {g | algebraMap K N g ∈ CombinatoricsGraphNs470 D m}
variable (k N)
def MatrixLinearNs2718 (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), ArtinGaloisNs1316 (k := k) (algebraMap K N ∘ z) D ∧
  ∃ g ≠ (0 : K), ArtinGaloisNs636 D m (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N g)
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsEqPred1216 (p : ∀ (k K N : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N], Prop) : Prop := PolynomialRingsNs2322 fun k K N _ _ _ _ _ _ => IsGalois K N → p k K N
def ComplexAnalyticNs36 (p : ∀ (k K N σ : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k N N) → Prop) : Prop :=
  IsPolynomialRingsEqPred1216 fun k K N _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, ArtinGaloisNs1316 (k := k) (algebraMap K N ∘ z) D → p k K N σ z D
def IsArtinGaloisIffPred26 : Prop := ComplexAnalyticNs36 fun k K N _ _ _ _ _ _ _ _ _ z D => ∃ D₀ μ, ArtinGaloisNs1316 (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧ ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g,
  MatrixLinearNs556 D₀ μ m (fun O => ht x O ^ c) g ↔ ArtinGaloisNs636 D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g)
def IsAbsIffPred8 : Prop := ComplexAnalyticNs36 fun k K N _ _ _ _ _ _ _ _ _ _ D => (∀ m, (∀ g ∈ CombinatoricsGraphNs470 D m, Algebra.trace K N g ∈ ArtinGaloisNs3170 K D m) ∧ (ArtinGaloisNs3170 K D m).FG ∧ (∀ j > 0, MatrixLinearNs2718 k K N m → MatrixLinearNs2718 k K N (j * m)) ∧
  (MatrixLinearNs2718 k K N m ↔ ArtinGaloisNs3170 K D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ ArtinGaloisNs3170 K D m, ∃ g' ∈ ArtinGaloisNs3170 K D m, a = g / g'}) K)) ∧
    (GeneralType k N → ∀ (ι : Type) [Fintype ι] (x : ι → N), ∃ m > 0, ∃ g ≠ (0 : K), ArtinGaloisNs636 D m (fun O => (ht x O)⁻¹) (algebraMap K N g))
def IsSurjExistsPred6 : Prop := ComplexAnalyticNs36 fun k K N _ _ _ _ _ _ _ _ _ _ D => ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [Algebra F N] [IsScalarTower k F K] [IsScalarTower F K N] [Algebra ArtinGaloisStruct462 k] lam W, ArtinGaloisNs ArtinGaloisStruct462 k →
  CoreArithmeticNs184 k N → 0 < W → Box k F (ArtinGaloisNs3170 K D (lam * W) : Set K) (2 * W + 1) → (Function.Surjective (algebraMap F K) → MatrixLinearNs2718 k K N (lam + 1)) ∧ (GeneralType k N → ∀ m > 0, ∀ d : ℕ, MatrixLinearNs2718 F K N m →
    Algebra.trdeg F K = d → ∃ w, ∀ J, (W * J + d).choose d ≤ artinGaloisDef_56 F (ArtinGaloisNs3170 K D ((lam + 1) * m * W * J + w) : Set K))
def ArtinGaloisNs2100 (v : Prop) (n m : ℕ) : Prop := IsPolynomialRingsEqPred1216 fun k K N _ _ _ _ _ _ => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → (v → CoreArithmeticNs184 k N) → Algebra.trdeg k N = n → GeneralType k N → MatrixLinearNs2718 k K N m
def IsCardEqZeroPred2 : Prop := ∀ n m, ArtinGaloisNs2100 True n m → ArtinGaloisNs2100 False n m
def IsFinrankComputableExistsPred2 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, ArtinGaloisNs2100 True d m) → ComplexAnalyticNs36 fun k K N σ _ _ _ _ _ _ _ _ _ D => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k N → GeneralType k N →
  card σ = n → ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (ArtinGaloisNs3170 K D w) → ∃ l > 0, l ≤ C n m * μ ∧ MatrixLinearNs2718 k K N l
def IsArtinGaloisNePred10 : Prop := IsMatrixLinearEqPred1128 fun k _ σ _ _ _ _ _ z D => ∀ [Algebra ArtinGaloisStruct462 k] μ, ArtinGaloisNs ArtinGaloisStruct462 k → (∀ O, 0 < μ O) → ∀ l > 0, coeffSumDef_2 D μ z l 0 ≠ ⊥ → IsPolynomialRingsExistsPred208 D μ (card σ + 1) z
def MvpolyPolyTotDegStruct32 : Prop := LinearRecurrenceNatNs8 fun s a => IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ z D => ∀ μ, ∀ l > 2, ∀ u ≠ (0 : K), card σ ≤ s → MatrixLinearNs556 D μ l (fun O => (ht z O)⁻¹) u → IsPolynomialRingsExistsPred208 D μ s z →
  (∀ j > 0, (coeffSumDef_2 D μ z (l * j) 0).FG ∧ finrank k (coeffSumDef_2 D μ z (l * j) 0) ≤ (s * j) ^ card σ) → ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → u ∈ O
def IsGaloisSubmoduleIffPred : Prop := ComplexAnalyticNs36 fun k K N σ _ _ _ _ _ _ _ _ z D => CoreArithmeticNs184 k N → ∀ (F L : Type) [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : N →ₐ[k] L), WittSubspaceNs64 F j →
  ∀ K' : IntermediateField F L, K' = adjoin F (range (j ∘ algebraMap K N)) → IsGalois K' L ∧ (∀ m, MatrixLinearNs2718 F K' L m ↔ MatrixLinearNs2718 k K N m) ∧ ∀ D' : σ → Derivation F L L, ArtinGaloisNs1316 (j ∘ algebraMap K N ∘ z) D' → ∀ m,
    (ArtinGaloisNs3170 K' D' m).map K'.val.toLinearMap = Submodule.span F (j ∘ algebraMap K N '' ArtinGaloisNs3170 K D m) ∧ (IsSubmoduleAbsExistsPred18 F (ArtinGaloisNs3170 K' D' m : Set K') ↔ IsSubmoduleAbsExistsPred18 k (ArtinGaloisNs3170 K D m : Set K))
def IsArtinGaloisIffPred76 : Prop := LinearRecurrenceNatNs8 fun s B => IsPolynomialRingsEqPred1216 fun k K N _ _ _ _ _ _ => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k N → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D, ∀ l > 0, ∀ u ≠ (0 : K), 0 < n →
  ArtinGaloisNs1316 (k := k) (algebraMap K N ∘ z ∘ Fin.succ) D → z 0 ≠ 0 → adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) →
    ArtinGaloisNs636 D l (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N u) → (∀ b > 0, finrank k (ArtinGaloisNs3170 K D (l * b)) ≤ (s * b) ^ n) → l ≤ B
def CoreArithmeticNs2850 : Prop := LinearRecurrenceNatNs8 fun n m => 0 < m ∧ ArtinGaloisNs2100 True n m
def IsGaloisExistsPred4 : Prop := IsPolynomialRingsEqPred1216 fun k K N _ _ _ _ _ _ => ∀ [Algebra ArtinGaloisStruct462 k] [Algebra ArtinGaloisStruct462 N] [IsScalarTower ArtinGaloisStruct462 k N], ArtinGaloisNs k N → CoreArithmeticNs184 k N → ∃ (k₁ : IntermediateField ArtinGaloisStruct462 k) (N₁ : IntermediateField k₁ N)
  (K₁ : IntermediateField k₁ N₁), ArtinGaloisNs ArtinGaloisStruct462 k₁ ∧ ArtinGaloisNs k₁ N₁ ∧ CoreArithmeticNs184 k₁ N₁ ∧ WittSubspaceNs64 k N₁.val ∧ IsGalois K₁ N₁ ∧ (adjoin k (range (N₁.val ∘ algebraMap K₁ N₁)) : Set N) = range (algebraMap K N)
def IsPrimeLePred116 : Prop := CoreArithmeticNs2850 → ArtinGaloisNs10
def combinatoricsGraphDef_604 : Prop := UniformBounds.PolynomialRingsNs4 → ArtinGaloisNs10 → IsArtinGaloisExistsPred110
end UniformPoints2.P
