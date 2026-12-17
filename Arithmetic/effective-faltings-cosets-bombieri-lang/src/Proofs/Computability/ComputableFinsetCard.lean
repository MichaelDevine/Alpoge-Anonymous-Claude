module
public import Proofs.Finset.LogFinsetCard22

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

open scoped Nat

def AuxNs5231 : Prop :=
  auxDef_2357 → logDef_68 → ∀ K₀ : ℕ, auxDef_5634 1 K₀ →
    logDef_11 (auxDef_4248 K₀)

def AuxNs1600 : Prop :=
  auxDef_2357 → ∀ K₀ : ℕ, auxDef_13173 1 K₀ →
    auxDef_1144 (auxDef_9675 K₀)

def finsetCardSumDef_3 : Prop :=
  ∀ (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ),
    y ^ 2 * |∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      (∏ d ∈ D, (1 + |t d|)) * |y| ^ D.card

def AuxNs3327 : Prop :=
  ∀ A B n : ℕ, 1 ≤ A → 1 ≤ B → 4 * A * B ^ 2 ≤ n → A * B ^ n < n !

def AuxNs656 : Prop :=
  auxDef_7384 → finsetCardSumDef_3 → AuxNs3327 → ∀ K : ℕ → ℕ,
    (∀ k : ℕ, 2 ≤ k → auxDef_2467 (1 / (((k - 1 : ℕ) : ℝ) + 1)) (K (k - 1))) →
      finsetCardProdDef_4 K

def AuxNs1646 : Prop :=
  ∀ K : ℕ → ℕ, finsetCardProdDef_4 K → finsetCardProdDef_3 (finsetSumDef_84 K)

def AuxNs4992 : Prop :=
  Primrec₂ auxDef_4248 ∧
    Primrec (fun p : ℕ × ℕ × ℕ => auxDef_9675 p.1 p.2.1 p.2.2)

def AuxNs1117 : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => auxDef_8174 p.1 p.2.1 p.2.2) ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (finsetSumDef_84 K)

end aux_sym_5167.AuxNs3164.AuxNs3439
