module
public import Proofs.Measure.MeasureMatrixZmod11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1062
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829

def aux_sym_709 (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : aux_decl_584 r := fun i j => (r - (i : ℕ)) • ω j + c j

def bound (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), ((aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N ω j μ : ℝ) * aux_sym_7793 r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂measureEnnrealDef p

def nnrealDef_10 (r : ℕ) (U : Set ℝ) (δ σ : ℝ≥0) : aux_decl_584 r :=
  fun i => aux_sym_9833.Cone.auxDef_5939 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • aux_sym_9676 U)

end aux_sym_10207.AuxNs829.AuxNs1062
