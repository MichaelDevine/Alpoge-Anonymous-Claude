module

public import Proofs.Measure.MeasureZmodPrime63
public import Proofs.Measure.MeasurePrimeFilterEq9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
open AuxNs112
def zmodDef_38 (v : auxDef_270 p) : OnePoint (ZMod p) → auxDef_270 p
  | OnePoint.infty => aux_sym_2184 auxDef_5722 v
  | (s : ZMod p) => e p 0 + s • aux_sym_2184 auxDef_5722 v
open Classical in
def zmodFinsetDef_13 (z : OnePoint (ZMod p) → M.F) : aux_sym_3096 p M :=
  aux_sym_48 p (Finset.univ.map (aux_sym_138 p)) fun v => z (Function.invFun (aux_sym_138 p) v)
def AuxNs112.aux_sym_9834 (X : AuxNs112 a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : auxDef_270 p) : M.F :=
  (zmodFinsetDef_13 fun s => X.F (zmodDef_38 v s)).auxDef_6872 j (0 : K) (auxDef_3599 p X.aux_sym_2786 j θ ϱ)

end aux_sym_4249.aux_sym_1256
