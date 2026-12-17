module

public import Proofs.Measure.MeasureZmodFilter12

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.Pair

open aux_sym_10207.AuxNs829

variable {Φ : Type} {r : ℕ}

def zmodDef_77 {m : ℕ} (v : AuxNs269) (e : Φ × Fin (r + 1) → ZMod m) : Φ × Fin (r + 1) → ZMod m :=
  match v with
  | none => fun p => e (p.1, Fin.rev p.2)
  | some u => fun p => aux_sym_8814 (u : ZMod m) (fun l => e (p.1, l)) p.2

def wt (ρ₀ : ℝ≥0) (α : Φ × Fin (r + 1)) : ℝ≥0 := ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀

end aux_sym_10207.Pair
