module
public import Proofs.Weierstrass.WeierstrassFilterLog
public import Mathlib.Computability.Partrec

@[expose] public section

namespace AuxNs3019

open Real

def auxDef_2528 (c : ℕ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def auxDef_8933 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P → c * logDef_64 A B ≤ filterDef_7 P

def finsetCardDef_10 (N : ℕ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ s : Finset (auxDef_2138 A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def auxDef_6322 (C₀ : ℝ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P : auxDef_2138 A B,
    |filterDef_7 P - P.naiveHeight| ≤ C₀ * logDef_64 A B

def finrankFinsetCardDef_3 (C₀ : ℕ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    ∀ G : AddSubgroup (auxDef_2138 A B), G.FG → ∀ s : Finset (auxDef_2138 A B),
      (∀ P ∈ s, P ∈ G ∧ auxDef_12862 P) → s.card ≤ C₀ ^ (1 + Module.finrank ℤ G)

def logDef_95 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B →
    ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(aux_sym_2112 A B : ℝ)| ≤ filterDef_7 P

def auxDef_555 (N : ℕ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P : auxDef_2138 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def weierstrassLogDef (c : ℝ) : Prop :=
  0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ weierstrassFilterDef_2 P

def auxDef_3730 : ℕ := 15

def auxDef_349 : ℕ := 8

def aux_sym_8617 : ℕ := 26 + 3 * auxDef_3730

def aux_sym_10097 (K : ℕ) : ℕ := 7 * K + 160

def auxDef_8848 : ℕ := 41 + 160 * aux_sym_8617

def auxDef_1983 : ℕ := 4 ^ auxDef_8848 * (4 ^ auxDef_8848 - 1) / 2

def finsetSumDef_133 : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (auxDef_8848 + 1)), ((i + 1) * (58).factorial) ^ 2

def auxDef_10609 : ℕ := 2 * (4 ^ (auxDef_8848 + 1) - 1) * finsetSumDef_133

def auxDef_12786 (K : ℕ) : ℕ := 2 * auxDef_1983 * aux_sym_10097 K

def auxDef_1353 (H : ℕ) : ℕ := 7 * 9 ^ H

def auxDef_1334 (K : ℕ) : ℕ :=
  (auxDef_1353 (1 + auxDef_349 * auxDef_12786 K) + 1) ^ 2 * (auxDef_12786 K + 1)

def auxDef_7795 (K : ℕ) : ℕ := max auxDef_10609 (auxDef_1334 K)

noncomputable def auxDef_9936 (K : ℕ) : ℝ := 1 / (auxDef_7795 K : ℝ)

noncomputable def auxDef_647 (K : ℕ) : ℝ := auxDef_9936 K / 6

noncomputable def auxDef_6442 (K : ℕ) : ℝ := auxDef_9936 K / 78

def auxDef_10102 : ℕ := 160 * aux_sym_8617 + 2

def aux_sym_7948 (K : ℕ) : ℕ := 20 * 4 ^ (auxDef_10102 - 1) * aux_sym_10097 K

def auxDef_7240 (K : ℕ) : ℕ :=
  max ((58).factorial * (2 * 4 ^ auxDef_10102))
    (auxDef_1353 (auxDef_349 * aux_sym_7948 K))

def auxDef_3712 (K : ℕ) : ℕ :=
  2 * ((auxDef_7240 K + 1) * (auxDef_7240 K + 1) * (2 * 4 ^ auxDef_7240 K)) + 1

def auxDef_13892 (K c : ℕ) : ℕ :=
  max (4 * (c + auxDef_349) * auxDef_7795 K + 1) (auxDef_3712 K ^ 2)

def auxDef_5999 : Prop :=
  ∀ K : ℕ, auxDef_2696 (1 / 50) K → auxDef_8933 (auxDef_9936 K)

def auxDef_8120 : Prop :=
  ∀ K : ℕ, auxDef_2696 (1 / 50) K → logDef_95 (auxDef_647 K)

def auxDef_5896 : Prop :=
  ∀ K : ℕ, auxDef_2696 (1 / 50) K → auxDef_555 (auxDef_7240 K)

def auxDef_639 : Prop :=
  ∀ K : ℕ, auxDef_2696 (1 / 50) K → finsetCardDef_10 (auxDef_3712 K)

def auxDef_6113 : Prop :=
  ∀ K c : ℕ, auxDef_2696 (1 / 50) K → auxDef_2528 c →
    finrankFinsetCardDef_3 (auxDef_13892 K c)

def auxDef_13126 : Prop :=
  ∀ K : ℕ, auxDef_2696 (1 / 50) K → weierstrassLogDef (auxDef_6442 K)

def auxDef_10409 : Prop := auxDef_6322 auxDef_349

def computableDef_169 : Prop :=
  Computable auxDef_7795 ∧ Computable auxDef_7240 ∧ Computable auxDef_3712 ∧
    Computable₂ auxDef_13892

end AuxNs3019
