module
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
open NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Fintype (card)

def coreArithmeticDef_200 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s)
    (f : M) : M :=
  abelianHeightsDef_608 D (Function.update τ b f) / abelianHeightsDef_608 D τ

def IsValLePred16 {M : Type} [Field M] (O : ValuationSubring M) (strict : Prop) (r f : M) : Prop :=
  O.valuation r ≤ 1 ∧ (strict → O.valuation f = 1 → O.valuation r < 1)

variable (G H : ℕ → ℕ)

def IsLogLePred86 : Prop := ∀ (E : ArtinGaloisNs758) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g s : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), (∀ q : ℚ, (q : E.K) ∈ O) →
  E.ConvexMeasureNs1988 g c → abelianHeightsDef_608 D τ ≠ 0 → ∀ strict : Prop,
  (∀ f ∈ gen c, AlgOfSize (G g) E.y f → IsValLePred16 O strict (coreArithmeticDef_200 D τ b f) f) →
    ∀ x, IsAlgebraic (gen c) x → AlgOfSize g E.y x → IsValLePred16 O strict (coreArithmeticDef_200 D τ b x) x

def ArtinGaloisNs2966 : Prop := ∀ (E : ArtinGaloisNs758) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.ConvexMeasureNs1988 g c → abelianHeightsDef_608 D τ ≠ 0 →
  ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → ∀ strict : Prop,
  (∀ f ∈ gen c, AlgOfSize (G g) E.y f →
    IsValLePred16 O strict (algebraMap E.K _ (coreArithmeticDef_200 D τ b f)) (algebraMap E.K _ f)) →
    ∀ x, IsAlgebraic (gen c) x → AlgOfSize g E.y x →
      IsValLePred16 O strict (algebraMap E.K _ (coreArithmeticDef_200 D τ b x)) (algebraMap E.K _ x)

def CoreArithmeticNs1744 : Prop := ∀ (E : ArtinGaloisNs758) (g s : ℕ) (D : Fin s → Derivation ℚ E.K E.K) (u : Fin s → E.K),
  card E.τ ≤ g → s ≤ g → (∀ a i, AlgOfSize g E.y (D a (E.y i))) → (∀ a, AlgOfSize g E.y (u a)) →
    AlgOfSize (G g) E.y (abelianHeightsDef_608 D u) ∧ AlgOfSize (G g) E.y (abelianHeightsDef_608 D u)⁻¹

def CoreArithmeticNs2358 : Prop := ∀ (E : ArtinGaloisNs758) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K)
  (τ₀ : Fin s → E.K), E.ConvexMeasureNs1988 g c → s ≤ g → (∀ a i, AlgOfSize g E.y (D a (E.y i))) →
  (∀ a, τ₀ a ∈ gen c ∧ AlgOfSize (H g) E.y (τ₀ a)) → ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 E.K F)
  (w : AbsoluteValue F ℝ), IsWittSubspaceMemPred14 (G g) E.y z → z.val (abelianHeightsDef_608 D τ₀) ≠ 0 →
    ∃ τ : Fin s → E.K, (∀ a, τ a ∈ gen c ∧ AlgOfSize (H g) E.y (τ a)) ∧ abelianHeightsDef_608 D τ ≠ 0 ∧
      z.val (abelianHeightsDef_608 D τ) ≠ 0 ∧ ∀ b, ∀ f ∈ gen c, AlgOfSize (H g) E.y f →
        w (z.val (coreArithmeticDef_200 D τ b f)) ≤ 1 ∧
          (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (coreArithmeticDef_200 D τ b f)) < 1)

def IsCoreArithmeticNeZeroPred40 : Prop := ∀ (E : ArtinGaloisNs758) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.ConvexMeasureNs1988 g c → s ≤ g →
  (∀ a i, AlgOfSize g E.y (D a (E.y i))) → (∀ a, τ a ∈ gen c ∧ AlgOfSize (H g) E.y (τ a)) → abelianHeightsDef_608 D τ ≠ 0 →
  ∀ (F : Type) [Field F] [CharZero F] (z : CoreArithmeticNs62 E.K F) (w : AbsoluteValue F ℝ), IsWittSubspaceMemPred14 (G g) E.y z →
  z.val (abelianHeightsDef_608 D τ) ≠ 0 → (∀ f ∈ gen c, AlgOfSize (H g) E.y f → w (z.val (coreArithmeticDef_200 D τ b f)) ≤ 1 ∧
    (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (coreArithmeticDef_200 D τ b f)) < 1)) →
  ∀ x, IsAlgebraic (gen c) x → AlgOfSize g E.y x →
    (∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ w (N : F) * w (z.val (coreArithmeticDef_200 D τ b x)) ≤ matrixLinearDef_886 w (G g)) ∧
      (IsNonarchimedean w → w ((G g).factorial : F) = 1 → w (z.val x) = 1 → w (z.val (τ b)) ≠ 1 →
        w (z.val (coreArithmeticDef_200 D τ b x)) < 1)

def CoreArithmeticNs3070 : Prop := ∀ G, IsAbsMemPred12 G → IsLogLePred86 G
def IsCoreArithmeticEqPred2932 : Prop := ArtinGaloisStruct676 → ∀ G, IsLogLePred86 G → ArtinGaloisNs2966 G
def IsCoreArithmeticEqPred1294 : Prop := ∀ G, CoreArithmeticNs3170 G → PolynomialRingsNs10.CoreArithmeticNs134 G → CoreArithmeticNs1744 G^[4]
def IsCoreArithmeticEqPred1302 : Prop := PolynomialRingsStruct296 → ∀ G, CoreArithmeticNs3170 G → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → CoreArithmeticNs1744 G^[4] → CoreArithmeticNs2358 G^[12] G
def IsCoreArithmeticEqPred1586 : Prop := ∀ G, CoreArithmeticNs3170 G → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → IsValExistsPred32 G → ArtinGaloisNs2966 G →
  CoreArithmeticNs1744 G^[4] → IsCoreArithmeticNeZeroPred40 G^[12] G

def ArtinGaloisNs1638 : Prop := CoreArithmeticNs3070 → IsCoreArithmeticEqPred2932 → IsCoreArithmeticEqPred1294 → IsCoreArithmeticEqPred1302 → IsCoreArithmeticEqPred1586 → IsPolynomialRingsEqPred1206

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
