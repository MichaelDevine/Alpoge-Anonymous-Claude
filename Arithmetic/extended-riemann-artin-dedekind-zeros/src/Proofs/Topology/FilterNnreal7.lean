module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6601

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs77

open Classical

variable {w : aux_sym_9833.AuxNs1686}

theorem of_nnreal_lem_277 {Γ : Type} [Fintype Γ] (c a b a' b' : ℝ≥0) (ha : c * a = a') (hb : c * b = b')
    (z : AuxStruct302 w Γ) :
    aux_sym_7087 (AuxStruct302.smul c (AuxNs207.add (AuxStruct302.aux_sym_8746 a) (AuxStruct302.smul b z))) (AuxNs207.add (AuxStruct302.aux_sym_8746 a') (AuxStruct302.smul b' z)) 0 := by
  intro X _
  subst ha hb
  simp only [AuxStruct302.smul, AuxNs207.add, AuxStruct302.auxDef_12680, AuxStruct302.aux_sym_8746]
  rw [aux_sym_10020.aux_sym_7451, smul_smul, smul_smul, dist_self]

end aux_sym_10207.AuxNs259.AuxNs6601
