module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

def distSumDef {A : aux_sym_279} (ν : aux_sym_279.AuxNs3 A) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * dist (ν.n ℓ) AuxNs423.o

def aux_sym_2836 {A : aux_sym_279} (ν : aux_sym_279.AuxNs3 A) (y : A.M.F) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)

def aux_sym_2300 (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)

def aux_sym_4646 {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, aux_sym_1797 → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  aux_sym_4518 Finset.univ fun j => t j • aux_sym_9505 W (Z j)

end aux_sym_9833
