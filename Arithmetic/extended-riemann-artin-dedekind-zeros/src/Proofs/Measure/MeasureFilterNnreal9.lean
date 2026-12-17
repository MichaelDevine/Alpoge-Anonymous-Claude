module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodFilter37

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs5754

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

def auxDef_568 (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) : Set ℝ := ⋃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), g.aux_sym_2084 i

variable {w : aux_sym_9833.AuxNs1686}

def nnrealDef_97 {sc : AuxStruct286} {g : aux_sym_6503} {i₀ kl aux_sym_2565 κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (aux_sym_10635 : ∀ i, w.AuxNs3805 sc (Q' i) (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1))) (ϖ : ℝ≥0) (R' : ℕ) :
    AuxStruct302 w (aux_sym_2880 (κ := κ) Q') :=
  AuxNs207.aux_sym_1960 (5 * m) (nnrealDef_221 ϖ R' (nnrealDef_22 (κ := κ) aux_sym_10635))

end aux_sym_10207.Filter.AuxNs5754
