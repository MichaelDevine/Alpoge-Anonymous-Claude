module
public import Proofs.Measure.MeasureZmodPrime193
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasurePolyZmodLt2
public import Proofs.Measure.MeasurePolyPrime4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime]

def aux_sym_8794 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : aux_sym_3096 p M :=
  aux_sym_48 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)

def zmodNnrealFinsetDef_13 (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

def zmodNnrealFinsetDef_25 (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * aux_sym_3839 N fun v => d v m μ / μ.toNNReal

def zmodNnrealFinsetDef_12 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => aux_sym_9833.aux_sym_23 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + zmodNnrealFinsetDef_13 N (a - c) m μ) / 2

def zmodNnrealFinsetDef_26 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => aux_sym_9833.aux_sym_23 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - zmodNnrealFinsetDef_13 N (a - c) m μ) / 2

def integralZmodPrimeDef (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in aux_decl_165 p, ((zmodNnrealFinsetDef_25 N (a - c) m μ : ℝ) ^ 2 - (zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) ^ 2) ∂measureEnnrealDef p

def nnrealDef_63 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then aux_sym_9676 U else if i = m then (1 - ε) • aux_sym_9676 U else 0

def nnrealDef_76 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then aux_sym_9676 U else if i = m then ε • aux_sym_9676 U else 0

variable {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

def zmodNnrealFinsetDef (S : aux_sym_10109 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_3096 p W.M :=
  (N.card : ℝ≥0)⁻¹ • aux_sym_8794 N fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v

end aux_sym_9833.Cone
