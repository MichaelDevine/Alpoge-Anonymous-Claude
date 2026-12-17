module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Submodule.SubmoduleLinearMapZmod19
public import Proofs.Measure.MeasurePolyZmodDefs2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_10109 D)

def aux_sym_225 (ι : ℕ ↪ ℕ) (r : ℕ) : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0) ω

def aux_sym_283 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (v : AuxNs269) : W.M.F :=
  zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v ⊞₂ ((r : ℝ≥0) / 2) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)

end aux_sym_10207.AuxNs829.AuxNs1876
