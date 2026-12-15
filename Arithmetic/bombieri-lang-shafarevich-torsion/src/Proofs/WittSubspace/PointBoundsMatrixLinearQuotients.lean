import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyLog
import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.WittSubspace.PointBoundsMvpolyPolyInf
import Proofs.CoreArithmetic.PointBoundsCoreArithmeticEq

noncomputable section
namespace Arithmetic2.PointBounds
open MvPolynomial NumberField Module Height Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 Arithmetic2.AllDegreesForm
open Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht tower)
open Fintype (card)

variable (E : ℕ → ℕ)

def MatrixLinearQuotientsNs : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent2 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDetDef_4 u v' (a w) ≠ 0) → (∀ w, matrixDetDef_4 u v' (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * artinGaloisDef_10 (E g) F

def IsMvpolyPolyLogHeightExistsPred48 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded2 g Φ → ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
    aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + finrank ℚ F * artinGaloisDef_10 (E g) F

def AbelianHeightsNs92 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : AbcStatement.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), IsWittSubspaceLePred70 g P T → IsWittSubspaceEqPred632 P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDetDef_90 (u β) ≠ 0) → ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F),
    IsWittSubspaceMemPred16 (G g) P z → (Exceptional (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * artinGaloisDef_10 (E g) F

def IsWittSubspaceEqPred1514 : Prop := WittSubspaceStruct50 → ∀ E, IsMvpolyPolyInfPlaceNeZeroPred4 E → MatrixLinearQuotientsNs fun g => E ((g + 1) ^ 3) + 1
def IsMonoEqPred : Prop := WittSubspaceStruct50 → ∀ E G, Monotone G → IsInfPlaceFinPlaceLogHeightExistsPred G → MatrixLinearQuotientsNs E →
  IsMvpolyPolyLogHeightExistsPred48 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def IsWittSubspaceEqPred68 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → MatrixLinearNs1300 IsInfPlaceFinPlaceLogHeightExistsPred → IsWittSubspaceEqPred1514 → IsMonoEqPred →
  (AbelianHeightsNs480 fun g => 2 ^ (10 * (g + 2) ^ 3)) → IsWittSubspaceEqPred1382 →
  ExplicitInequalities.WittSubspaceNs218 fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)
def IsWittSubspaceEqPred402 : Prop := ∀ E a G G', CoreArithmeticNs24 a G G' → IsMvpolyPolyDerivExistsPred30 G → MatrixLinearQuotientsNs E →
  AbelianHeightsNs92 (fun g => E (2 * (g + 1) ^ 4)) G'
def IsWittSubspaceEqPred692 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → WittSubspaceNs1084.CombinatoricsGraphNs824 → WittSubspaceNs1084.IsFinrankAbsSumExistsPred2 → MatrixLinearNs1300 IsMvpolyPolyDerivExistsPred30 →
  MatrixLinearNs1300 PolynomialRingsNs1506 → IsPolynomialRingsEqPred690 → IsWittSubspaceEqPred556 → IsWittSubspaceEqPred1510 → IsWittSubspaceEqPred402 → IsWittSubspaceEqPred1514 → IsWittSubspaceEqPred1382 →
  ExplicitInequalities.AbelianHeightsBoundsNs fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)
def WittSubspaceNs90 : Prop := WittSubspaceStruct50 → IsWittSubspaceEqPred1514 → IsWittSubspaceEqPred1382 → ExplicitInequalities.IsFinPlaceLogHeightFinrankExistsPred fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)

end Arithmetic2.PointBounds
