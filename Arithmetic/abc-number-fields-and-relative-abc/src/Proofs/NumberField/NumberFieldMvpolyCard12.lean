import Proofs.WittVector.WittNumberFieldMvpoly69

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349

def auxDef_4097 (q t : ℕ) : ℕ := 6 * q * (t + 1)
def auxDef_3824 (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def auxDef_2581 (s m κ d q t : ℕ) : ℕ := aux_decl_644 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ

def auxDef_10494 (q r : ℕ) (h o A J : ℝ) (w : AuxNs4792 r → ℝ) (x : AuxNs4792 r) : ℝ :=
  if x = AuxNs4792.aux_sym_1845 ∨ x = AuxNs4792.aux_decl_84 then (h + o) / J
  else if x = AuxNs4792.beta then (q * h - A + o) / (r * J)
  else if x = AuxNs4792.aux_sym_216 then (A + o) / J else w x

def aux_decl_797 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * auxDef_2895 q m + 9 * d * q) * h

def auxDef_10115 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : AuxNs4792 (auxDef_4097 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * auxDef_10147 q s (auxDef_3824 s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ
        (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) 0 ∧
    auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ
        (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) 0 +
        1 / (auxDef_2581 s m κ d q t : ℝ) ≤
      auxDef_11499 s (auxDef_3824 s q t) m *
        (d * (auxDef_2895 q m * (h - o) + (1 - 2 / (auxDef_4097 q t : ℝ)) * A - N - o) / aux_decl_797 d q m h)

def auxDef_12579 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : AuxNs4792 (auxDef_4097 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ
          (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) j ∧
      auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ
          (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) j +
          1 / (auxDef_2581 s m κ d q t : ℝ) ≤
        auxDef_4798 d q s (auxDef_3824 s q t) m κ j * (d * (h - o) / aux_decl_797 d q m h)

def AuxNs4279 : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, auxDef_4798 d q s (auxDef_3824 s q t) m κ j ≤ auxDef_2581 s m κ d q t) ∧
    Fintype.card (AuxNs4792 (auxDef_4097 q t)) ≤ auxDef_2581 s m κ d q t ∧ 5 ≤ auxDef_2581 s m κ d q t ∧ d + 1 ≤
        auxDef_2581 s m κ d q t ∧
    m + 1 ≤ auxDef_2581 s m κ d q t ∧ q + (auxDef_4097 q t) ^ 4 + auxDef_2895 q m + 1 ≤ auxDef_2581 s m κ d q t ∧
    2 ≤ auxDef_4097 q t ∧ 5 * s + 2 ≤ auxDef_3824 s q t ∧
    10 * d * (2 * auxDef_2895 q m + 9 * d * q) ≤ auxDef_2581 s m κ d q t

end aux_sym_5167.AuxNs477
