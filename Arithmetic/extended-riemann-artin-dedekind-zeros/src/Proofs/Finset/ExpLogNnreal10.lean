module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

abbrev aux_sym_2427 : Type := ℕ → ℤ → ℝ≥0

namespace aux_sym_2427

def aux_sym_3831 (P : aux_sym_2427) (h η : ℝ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if 0 < μ then P j (⌈Real.log (μ / h) / η⌉ - 1) else 0

def AuxNs149 (P : aux_sym_2427) (m : ℕ) (k₀ k₁ : ℤ) : Prop :=
  (∀ k, Antitone fun j => P j k) ∧ (∀ j k, P j k ≤ 1) ∧ (∀ j k, m ≤ j → P j k = 0) ∧
    ∀ j k, P j k ≠ 0 → k₀ ≤ k ∧ k < k₁

def wt (P : aux_sym_2427) (η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁,
    (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))

def aux_decl_583 (f : ℤ → ℕ) : aux_sym_2427 := fun j k => if j < f k then 1 else 0

open Classical in
def aux_sym_217 (P : aux_sym_2427) (m : ℕ) (θ : ℝ≥0) (k : ℤ) : ℕ :=
  ((Finset.range m).filter fun j => θ < P j k).card

def AuxNs1675 (P : aux_sym_2427) (ν : ℝ) : Prop :=
  ∀ j k, 0 < P (j + 1) k → 1 / ν ≤ (P j k : ℝ) - P (j + 1) k

end aux_sym_2427

end aux_sym_10207
