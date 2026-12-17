import Proofs.Matrix.MatrixDetComplex36
import Proofs.General.AuxLemmas514
import Proofs.NumberField.NumberFieldMod
import Proofs.Matrix.MatrixComplexNorm


noncomputable section

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654

def auxDef_6738 : Prop :=
  ∀ x : ℕ, 2 ^ 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 5)

def auxDef_3716 : Prop :=
  ∀ r x a j : ℕ, a ≤ ack r x → a ^ 2 ^ j ≤ ack (r + 3 * j) x

def auxDef_9919 : Prop :=
  ∀ g : ℕ, AuxNs2202.expSumProdDef g ≤ 3 ^ g

def auxDef_5826 : Prop :=
  ∀ g : ℕ, 1 / (2 : ℝ) ^ (2 * g * g + g + 1) ≤ auxDef_3654 g

def auxDef_12488 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 → expSumDef_8 g c ≤ (1 + 4 / c ^ 2) ^ g

def auxDef_12620 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 →
    expSumDef_7 g c ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g

def auxDef_13415 : Prop :=
  auxDef_6738 → auxDef_9919 → auxDef_5826 →
    ∀ g : ℕ, auxDef_1384 g ≤ auxDef_13551 4 g

def auxDef_3578 : Prop :=
  auxDef_6738 → auxDef_5826 → auxDef_12488 →
    ∀ g : ℕ, auxDef_1986 g (auxDef_3654 g) ≤ auxDef_13551 4 g

def auxDef_10731 : Prop :=
  auxDef_6738 → auxDef_5826 → auxDef_12620 →
    ∀ g : ℕ, auxDef_7824 g ≤ auxDef_13551 4 g

def auxDef_448 : Prop :=
  ∀ g : ℕ, 4 * AuxNs4304.aux_sym_5756 g ≤ auxDef_13551 4 g

def auxDef_13292 : Prop :=
  ∀ g M : ℕ, 1 ≤ 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g * (auxDef_13551 4 (g + M) : ℝ)

def auxDef_3385 : Prop :=
  auxDef_6738 → auxDef_3716 →
    (∀ g, auxDef_1384 g ≤ auxDef_13551 4 g) →
    (∀ g, auxDef_1986 g (auxDef_3654 g) ≤ auxDef_13551 4 g) →
    (∀ g, auxDef_7824 g ≤ auxDef_13551 4 g) →
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (aux_sym_9554 h_step_21805 : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ auxDef_13551 r g) → (∀ g, aux_sym_9554 g ≤ auxDef_13551 r g) →
      (∀ g, h_step_21805 g ≤ auxDef_13551 r g) → ∀ g,
        auxDef_8709 k m auxDef_7824 auxDef_1384
            (fun g => auxDef_1986 g (auxDef_3654 g)) (fun _ => 4) (fun _ => 12) aux_sym_9554 h_step_21805 g ≤
          auxDef_13551 (r + 15) g

def auxDef_2693 : Prop :=
  (∀ g, auxDef_1384 g ≤ auxDef_13551 4 g) ∧
    (∀ g, auxDef_1986 g (auxDef_3654 g) ≤ auxDef_13551 4 g) ∧
    (∀ g, auxDef_7824 g ≤ auxDef_13551 4 g) ∧ auxDef_448 ∧
    auxDef_13292 ∧
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (aux_sym_9554 h_step_21805 : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ auxDef_13551 r g) → (∀ g, aux_sym_9554 g ≤ auxDef_13551 r g) →
      (∀ g, h_step_21805 g ≤ auxDef_13551 r g) → ∀ g,
        auxDef_8709 k m auxDef_7824 auxDef_1384
            (fun g => auxDef_1986 g (auxDef_3654 g)) (fun _ => 4) (fun _ => 12) aux_sym_9554 h_step_21805 g ≤
          auxDef_13551 (r + 15) g

end aux_sym_5167.aux_sym_6953

