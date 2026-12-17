import Proofs.Finset.LogNnrealFinset4

section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_5167.E.AuxNs1675
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315
open aux_sym_4249.AuxNs1028.AuxStruct10 (aux_decl_429)

def auxDef_146 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |auxDef_3573 d b - auxDef_3573 d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def aux_sym_2654 : Prop := ∀ (L : Type) [aux_sym_7861 L] (y : aux_sym_6440 L) (v : ℝ≥0), 0 < v →
  y.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = auxDef_3573 (Real.sqrt v) c

def aux_sym_7322 : Prop := ∀ (L : Type) [aux_sym_7861 L] (x w : aux_sym_6440 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  aux_decl_247 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def aux_sym_1491 : Prop := ∀ (A : aux_sym_279) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v → dist (A.auxDef_6224 P y) w ≤ e →
  aux_decl_247 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end aux_sym_5167.E.AuxNs1675

namespace aux_sym_5167.E.AuxNs1675

def auxDef_11158 : Prop := aux_sym_8671 → aux_sym_4170
def aux_decl_723 : Prop := aux_sym_2206 → aux_sym_8671 → aux_sym_4170 → AuxNs358
def auxDef_11971 : Prop := aux_sym_6736 → aux_sym_7689
def auxDef_12420 : Prop := auxDef_146 → aux_sym_2654 → aux_sym_7322
def auxDef_14020 : Prop := aux_sym_7322 → aux_sym_1491

end aux_sym_5167.E.AuxNs1675
