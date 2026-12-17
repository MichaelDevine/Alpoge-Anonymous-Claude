module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833

def auxDef_8068 (a : ℝ) (cH : ℕ) : ℝ := (a + 12) * cH + 10 * (a + 8)

def auxDef_11631 (d q₀ : ℕ) (x a : ℝ) : ℝ := (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30))

def auxDef_6217 (x a : ℝ) : ℕ := ⌈x ^ (2 * (a + 30))⌉₊

def logDef_15 (x a : ℝ) (P : ℕ) : ℕ := ⌈Real.log P * x ^ (a + 30)⌉₊

def logDef_49 (x a : ℝ) (q₀ P : ℕ) : ℕ := logDef_15 x a P + ⌈3 * logDef_15 x a P * Real.log q₀ / Real.log P⌉₊

def logDef_94 (x a : ℝ) (P : ℕ) : ℝ := Real.log P / (auxDef_6217 x a * logDef_15 x a P)

def auxDef_9361 (h x : ℝ) (q₀ : ℕ) : ℝ := h * x / (q₀ : ℝ) ^ 3

def auxDef_4700 (x a h : ℝ) (q₀ P : ℕ) (hβ : 0 < auxDef_9361 h x q₀) (hη : 0 < logDef_94 x a P)
    (aux_sym_600 : logDef_94 x a P ≤ 1 / 50) : aux_sym_6503 :=
  ⟨auxDef_9361 h x q₀, logDef_94 x a P, auxDef_6217 x a * logDef_49 x a q₀ P, hβ, hη, aux_sym_600⟩

def logDef_149 (lo : ℝ) (P : ℕ) : ℕ := ⌈Real.log (lo ^ 2) / Real.log P⌉₊

def logDef_48 (x η' : ℝ) (q₀ : ℕ) : ℕ := ⌈Real.log ((q₀ : ℝ) ^ 2 / x) / η'⌉₊

def expDef_56 (x η' h : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h) (hη : 0 < η') (aux_sym_600 : η' ≤ 1 / 50) : aux_sym_6503 :=
  ⟨h * Real.exp (-(logDef_48 x η' q₀ * η')), η', logDef_48 x η' q₀ + K₁, mul_pos hh (Real.exp_pos _), hη, aux_sym_600⟩

end aux_sym_10207.AuxNs6602
