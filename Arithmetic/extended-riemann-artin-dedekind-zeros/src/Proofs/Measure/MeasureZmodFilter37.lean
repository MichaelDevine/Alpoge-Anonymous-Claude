module

public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

variable {w : aux_sym_9833.AuxNs1686}

abbrev AuxStruct196 (κ m : ℕ) : Type := Fin κ × Fin (m + 1)

abbrev aux_sym_8954 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) : Type := ↥𝓔 × (AuxStruct196 κ m → ZMod N)

def finsetDef_400 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) : aux_sym_8954 𝓔 N → AuxStruct196 κ m → ℤ :=
  fun x α => (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ)

def aux_sym_10576 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : AuxStruct302 w (aux_sym_8954 𝓔 N) :=
  nnrealDef_221 ϖ R fun v => auxDef_66 m v (finsetDef_400 𝓔 N)

def aux_sym_2578 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : AuxStruct302 w (aux_sym_8954 𝓔 N) :=
  AuxNs207.aux_sym_1960 (5 * m) (aux_sym_10576 (w := w) 𝓔 N ϖ R)

def nnrealFinsetIndicatorDef_5 (g : aux_sym_6503) {κ m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565),
    if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (g.aux_sym_2084 i).indicator 1 μ else 0

def zmodFinsetDef_5 {κ m : ℕ} {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {N N₁ : ℕ} (x : aux_sym_8954 𝓔 N) (D : AuxStruct196 κ m → ZMod N₁) :
    aux_sym_8954 𝓔 N :=
  (x.1, zmodDef_292 x.2 D)

end aux_sym_10207.Filter
