import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic318
import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmeticLtPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmetic1300
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix124


noncomputable section

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs3868

def IsCoreArithmeticLePred232 : Prop :=
  ∀ x : ℕ, 2 ^ 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 5)

def IsCoreArithmeticLePred122 : Prop :=
  ∀ r x a j : ℕ, a ≤ ack r x → a ^ 2 ^ j ≤ ack (r + 3 * j) x

def IsCoreArithmeticLePred358 : Prop :=
  ∀ g : ℕ, CoreArithmeticNs1230.expAbsSumDef g ≤ 3 ^ g

def IsCoreArithmeticLePred204 : Prop :=
  ∀ g : ℕ, 1 / (2 : ℝ) ^ (2 * g * g + g + 1) ≤ coreArithmeticDef_764 g

def IsCoreArithmeticLePred446 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 → expSumDef_8 g c ≤ (1 + 4 / c ^ 2) ^ g

def IsCoreArithmeticLePred452 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 →
    expSumDef_6 g c ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g

def IsCoreArithmeticLePred482 : Prop :=
  IsCoreArithmeticLePred232 → IsCoreArithmeticLePred358 → IsCoreArithmeticLePred204 →
    ∀ g : ℕ, coreArithmeticDef_318 g ≤ coreArithmeticDef_2796 4 g

def IsCoreArithmeticLePred114 : Prop :=
  IsCoreArithmeticLePred232 → IsCoreArithmeticLePred204 → IsCoreArithmeticLePred446 →
    ∀ g : ℕ, matrixLinearDef_234 g (coreArithmeticDef_764 g) ≤ coreArithmeticDef_2796 4 g

def IsCoreArithmeticLePred382 : Prop :=
  IsCoreArithmeticLePred232 → IsCoreArithmeticLePred204 → IsCoreArithmeticLePred452 →
    ∀ g : ℕ, coreArithmeticDef_1654 g ≤ coreArithmeticDef_2796 4 g

def IsCoreArithmeticLePred10 : Prop :=
  ∀ g : ℕ, 4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g ≤ coreArithmeticDef_2796 4 g

def IsCoreArithmeticLePred480 : Prop :=
  ∀ g M : ℕ, 1 ≤ 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g * (coreArithmeticDef_2796 4 (g + M) : ℝ)

def IsCoreArithmeticLePred104 : Prop :=
  IsCoreArithmeticLePred232 → IsCoreArithmeticLePred122 →
    (∀ g, coreArithmeticDef_318 g ≤ coreArithmeticDef_2796 4 g) →
    (∀ g, matrixLinearDef_234 g (coreArithmeticDef_764 g) ≤ coreArithmeticDef_2796 4 g) →
    (∀ g, coreArithmeticDef_1654 g ≤ coreArithmeticDef_2796 4 g) →
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (CoreArithmeticNs3500 h_step_hyp_24636 : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ coreArithmeticDef_2796 r g) → (∀ g, CoreArithmeticNs3500 g ≤ coreArithmeticDef_2796 r g) →
      (∀ g, h_step_hyp_24636 g ≤ coreArithmeticDef_2796 r g) → ∀ g,
        coreArithmeticDef_1826 k m coreArithmeticDef_1654 coreArithmeticDef_318
            (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) (fun _ => 4) (fun _ => 12) CoreArithmeticNs3500 h_step_hyp_24636 g ≤
          coreArithmeticDef_2796 (r + 15) g

def IsCoreArithmeticLePred86 : Prop :=
  (∀ g, coreArithmeticDef_318 g ≤ coreArithmeticDef_2796 4 g) ∧
    (∀ g, matrixLinearDef_234 g (coreArithmeticDef_764 g) ≤ coreArithmeticDef_2796 4 g) ∧
    (∀ g, coreArithmeticDef_1654 g ≤ coreArithmeticDef_2796 4 g) ∧ IsCoreArithmeticLePred10 ∧
    IsCoreArithmeticLePred480 ∧
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (CoreArithmeticNs3500 h_step_hyp_24636 : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ coreArithmeticDef_2796 r g) → (∀ g, CoreArithmeticNs3500 g ≤ coreArithmeticDef_2796 r g) →
      (∀ g, h_step_hyp_24636 g ≤ coreArithmeticDef_2796 r g) → ∀ g,
        coreArithmeticDef_1826 k m coreArithmeticDef_1654 coreArithmeticDef_318
            (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) (fun _ => 4) (fun _ => 12) CoreArithmeticNs3500 h_step_hyp_24636 g ≤
          coreArithmeticDef_2796 (r + 15) g

end Arithmetic2.AbelianHeights

