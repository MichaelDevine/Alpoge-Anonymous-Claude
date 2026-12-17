module

public import Proofs.Measure.MeasureZmodPrime157

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def nnrealFinsetDef_7 (T : ∀ l : Λ, AuxNs218 D n η l) (a : Λ × Fin n → ℝ≥0) : aux_sym_6687 W n := fun E =>
  aux_sym_4518 Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E

def finsetSumDef_101 (D : AuxNs413 W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : aux_sym_6687 W n :=
  nnreal_aux_3 D n fun _ => 1 - ∑ l ∈ Λ, aux_sym_6937 η l

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
