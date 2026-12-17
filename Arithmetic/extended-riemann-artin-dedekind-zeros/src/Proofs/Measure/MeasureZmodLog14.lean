module

public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistLogNnreal8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

def nnrealDef_188 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  integralNnrealFinsetDef n a a + integralNnrealFinsetDef n b b - 2 * integralNnrealFinsetDef n a b

def zmodDef_178 (Q Q' : ℕ) (x : ZMod Q) (d : ZMod Q') : ZMod Q :=
  x + ((d.val : ℕ) : ZMod Q)

def auxDef_12108 (sc : AuxStruct286) : Prop :=
  (10 : ℝ) ^ 5000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) ∧ sc.e ≤ sc.T ^ (-20 : ℝ)

def aux_decl_302 (sc : AuxStruct286) (k : ℕ) : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ k))

def auxDef_10536 (sc : AuxStruct286) : ℝ := aux_decl_302 sc 3

structure ZmodNnrealStruct {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ζ : ZmodDistLogStruct2 w sc q a) : Prop where
  aux_sym_9005 : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → |aux_sym_2804 (ζ.Y X) ^ 2 - integralNnrealFinsetDef sc.n a a| ≤ 1 / sc.T
  zmod_fld_8 : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X →
    |aux_sym_6129 (ζ.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) - integralNnrealFinsetDef_3 sc.n a| ≤ 1 / sc.T
  approx : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → w.aux_sym_49 (ζ.Y X) sc.G sc.G (1 / sc.T)

def auxDef_198 (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (a : ℕ → ℝ → ℝ≥0) (q' : ℕ) [NeZero q'] : Prop :=
  ∀ (Q : ℕ) [NeZero Q], (q' : ℝ) * sc.T ^ 4 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ J : w.AuxNs3805 sc Q a,
    ∀ (B : aux_sym_1797 → ZMod Q) (X : aux_sym_1797 → ZMod q'), AuxNs2909 (fun o => (B o, X o)) →
      aux_sym_6129 (J.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B) ≤ (sc.T ^ 3)⁻¹

end aux_sym_10207.aux_sym_7357
