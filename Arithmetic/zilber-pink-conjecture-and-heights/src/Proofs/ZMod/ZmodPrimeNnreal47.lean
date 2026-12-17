module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasurableMeasureIntegral75

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)

def zmodNnrealDef_33 (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → aux_sym_1797 → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.aux_decl_413 S n b fun ω α => zmodDef_11 E i j (s : ZMod (p ^ n)) α ω

def auxDef_1360 (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

def cardDef_67 (aux_sym_1872 T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + k ^ 2 * aux_sym_2300 (8 * card * τ) (3 * T ^ 2))

end aux_sym_9833
