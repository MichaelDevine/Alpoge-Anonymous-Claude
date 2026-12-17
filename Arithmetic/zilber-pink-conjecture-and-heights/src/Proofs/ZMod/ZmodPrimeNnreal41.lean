module
public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasureZmodPrime172

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

def zmodOptionDef_3 (p : ℕ) (s : Option ℤ) : OnePoint (ZMod p) :=
  s.elim OnePoint.infty fun s => ((s : ZMod p) : OnePoint (ZMod p))

def zmodOptionDef_4 {p n : ℕ} {I : Type} (E : I → aux_sym_1797 → ZMod (p ^ n)) (i j : I) (s : Option ℤ) : aux_sym_1797 → ZMod (p ^ n) :=
  s.elim (E j) fun s ω => E i ω + (s : ZMod (p ^ n)) * E j ω

def primeNnrealFinsetDef_4 (p n : ℕ) [Fact p.Prime] {I : Type} (b : I → ℕ → ℝ → ℝ≥0) (i j : I) (A : Finset I) (t : ℝ≥0) : ℝ :=
  t * Cone.aux_sym_127 p n (b j) +
    ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p fun μ => b i m μ - b j m μ) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.aux_sym_127 p n (b α)

end aux_sym_9833.Field
