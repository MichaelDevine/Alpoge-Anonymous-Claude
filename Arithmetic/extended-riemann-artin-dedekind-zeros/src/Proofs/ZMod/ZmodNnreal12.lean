module

public import Proofs.Measure.MeasureMatrixZmod11

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

def nnrealDef_146 (r : ℕ) (b c : ℕ → ℝ → ℝ≥0) : aux_decl_584 r := fun i j μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ

def nnrealDef_140 (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : aux_decl_584 r :=
  fun i j μ => c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b j μ

def zmodDef_279 {p : ℕ} : OnePoint (ZMod p) → ℤ := fun v => OnePoint.elim v 0 fun k => ((k.val : ℕ) : ℤ)

end aux_sym_10207.AuxNs214
