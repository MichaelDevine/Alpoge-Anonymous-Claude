module
public import Proofs.Measure.MeasureIntegralZmod9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs5731
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

def zmodDef_142 {r n : ℕ} (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (j : ℕ) : aux_sym_1797 → Fin (r + 1) → ZMod p :=
  fun ω α => aux_sym_1611 p j (Z ω α)

def nnrealDef_187 (r : ℕ) (ω c : ℝ → ℝ≥0) (i : Fin (r + 1)) : ℝ → ℝ≥0 := (r - (i : ℕ)) • ω + c

def zmodNnrealFinsetDef_4 (D : AuxNs413 W) {r : ℕ} (γ : Fin (r + 1) → ℝ → ℝ≥0) (e : aux_sym_1797 → Fin (r + 1) → ZMod p) : AuxNs269 → W.M.F
  | none => aux_sym_4518 Finset.univ fun i => D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (γ (Fin.rev i))) fun ω => e ω i
  | some u => aux_sym_4518 Finset.univ fun i => D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (γ i)) fun ω => aux_sym_8814 (u : ZMod p) (e ω) i

end aux_sym_10207.AuxNs829.AuxNs5731
