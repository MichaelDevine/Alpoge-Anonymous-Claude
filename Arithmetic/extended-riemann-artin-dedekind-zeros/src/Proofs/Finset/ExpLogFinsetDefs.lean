module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833

structure AuxNs1583 (η : ℝ) (e : ℝ → ℝ) : Prop where
  supp : ∀ x, e x ≠ 0 → x ∈ Set.Ioo (1 - η / 4) (1 + η / 2)
  nonneg : ∀ x, 0 ≤ e x
  fld_1267 : ∀ x, e x ≤ 1 / 2
  aux_sym_10973 : ∀ x y, |e x - e y| ≤ (2 / η + 1) * |x - y|
  low : ∀ x ∈ Set.Icc (1 - η / 8) (1 + η / 8), 1 / 8 ≤ e x

def expDef_52 (e : ℝ → ℝ) (h : ℝ) (r : ℤ) : ℝ := e (Real.exp (r * h))

def auxDef_1837 (η h : ℝ) : ℕ := ⌈η / h⌉₊

def finsetSumDef_140 (e : ℝ → ℝ) (η h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(auxDef_1837 η h : ℤ)) (auxDef_1837 η h), expDef_52 e h r

def finsetSumDef_141 (e : ℝ → ℝ) (η h : ℝ) (j₁ j₂ t : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico j₁ j₂, expDef_52 e h (t - j)) / finsetSumDef_140 e η h

def logDef_107 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) (μ : ℝ) : ℝ :=
  if 0 < μ then finsetSumDef_141 e η h j₁ j₂ ⌊Real.log (μ / β) / h⌋ else 0

def aux_sym_6634 (η x : ℝ) : ℝ := max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) / η

end aux_sym_9833
