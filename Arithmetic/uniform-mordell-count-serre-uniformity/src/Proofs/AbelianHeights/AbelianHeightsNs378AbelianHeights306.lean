module
public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists
public import Proofs.ArtinGalois.CurvesFinrankNcardStruct2

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module Real AbcStatement Height
open Corollaries.ArtinGaloisNs490 Corollaries.Curves Corollaries.WittSubspaceNs402 Corollaries.CoreArithmeticNs1128 Arithmetic2.V.EffectiveForm

def abelianHeightsDef_306 (B : ℕ) : ℕ := B + 10200

def abelianHeightsDef_342 (B : ℕ) : ℕ := 136 * (2 * abelianHeightsDef_306 B ^ 2 + 10)

def abelianHeightsDef_66 (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  polynomialRingsDef_864 (abelianHeightsDef_306 B ^ 2) (R (abelianHeightsDef_306 B ^ 2) (abelianHeightsDef_342 B))
      (C (abelianHeightsDef_306 B ^ 2) (abelianHeightsDef_342 B) + 10) +
    2 * (2 * abelianHeightsDef_306 B) *
      (B + artinGaloisDef_1324 (2 * abelianHeightsDef_306 B) (U (4 * (4 * (2 * abelianHeightsDef_306 B) + 1) ^ 3))) + 1

def abelianHeightsDef_820 (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  B + 2 + abelianHeightsDef_66 R C U (B + 2) + 1

def abelianHeightsDef_646 (M t : ℕ) : ℕ := (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2)

def abelianHeightsDef_324 (G : ℕ → ℕ) : ℕ :=
  abelianHeightsDef_820 (fun M t => G (abelianHeightsDef_646 M t) + M) (fun M t => G (abelianHeightsDef_646 M t) + 1)
    (fun c => G (c + 2)) (G 7)

def abelianHeightsDef_186 {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) :
    (Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M) → K :=
  Sum.elim (Sum.elim e e') (Sum.elim (fun p => e p.1 - e p.2) fun p => e' p.1 - e' p.2)

def coreArithmeticDef_2142 {K : Type} [Field K] {M : ℕ} (e : Fin M → K) (x : K) : Unit ⊕ Fin M → K :=
  Sum.elim (fun _ => x) fun a => x - e a

def IsPolynomialRingsExistsPred158 : Prop :=
  ∀ (G : ℕ → ℕ) (g M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K),
    IsWittSubspaceLePred134 G → 2 * M ^ 2 + 3 * M + 2 ≤ g → finrank ℚ K ≤ g → (G g + M : ℕ) < T.encard →
      ∃ x ∈ T, (∀ a, x ≠ e a) ∧ IsPrimeSpectrumPropPred6 (abelianHeightsDef_186 e e') (coreArithmeticDef_2142 e x) (fun _ _ => 1)
        (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (abelianHeightsDef_186 e e' j) +
          ∑ l, logHeight₁ (coreArithmeticDef_2142 e x l)) + (log |(discr K : ℝ)| / (g + 1) + G g))

def IsFinrankNePred : Prop :=
  ∀ (M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (x : K) (E : ℝ), 0 < M →
    IsPrimeSpectrumInjNeZeroPred e → IsPrimeSpectrumInjNeZeroPred e' → (∀ a, x ≠ e a) →
      IsPrimeSpectrumPropPred6 (abelianHeightsDef_186 e e') (coreArithmeticDef_2142 e x) (fun _ _ => 1) E →
        finrank ℚ K * matrixLinearDef_792 e e' x ≤ E

def IsAbelianHeightsLtPred14 : Prop :=
  ∀ (G : ℕ → ℕ) (M t : ℕ), 0 < M → IsWittSubspaceLePred134 G →
    IsDiscrFinrankNcardExistsPred M 2 t (G (abelianHeightsDef_646 M t) + M) (G (abelianHeightsDef_646 M t) + 1)

def IsAbelianHeightsEqPred1172 : Prop := IsPolynomialRingsExistsPred158 → IsFinrankNePred → IsAbelianHeightsLtPred14

def IsAbelianHeightsEqPred884 : Prop :=
  SchemesCurvesNs184 → NatDegStruct12 → ∀ G : ℕ → ℕ, IsFinrankNcardAbsEqZeroPred G → IsNcardNatDegLePred (G 7)

end Corollaries.AbelianHeightsNs378
