module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureZmodPrime162

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

def auxDef_5939 (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

def aux_decl_413 {σ : Type} [Fintype σ] (S : aux_sym_10109 D) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : aux_sym_1797 → σ → ZMod (p ^ n)) : W.M.F :=
  aux_sym_4518 Finset.univ fun α => zmodPrimeNnrealDef_6 S n (a α) fun ω => E ω α

def aux_decl_156 (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (b i))

def aux_sym_127 (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (a i))

def aux_sym_6029 (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (b i))

def zmodNnrealDef_14 (S : aux_sym_10109 D) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  aux_sym_5829 (zmodPrimeNnrealDef_6 S n a) (zmodPrimeNnrealDef_6 S n c) E₁ E₂ v

end aux_sym_9833.Cone
