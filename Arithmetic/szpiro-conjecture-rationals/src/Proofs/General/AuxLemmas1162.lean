module
public import Proofs.Finset.LogFinsetSum5
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe22
public import Proofs.NumberField.NumberFieldPlacePolyLe6
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly37
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly126
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly125
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank21
public import Proofs.NumberField.NumberFieldPolyMatrixEq
public import Proofs.Polynomial.PolyNormNnreal
public import Proofs.Polynomial.PolyRingHomAlgHomEq7
public import Proofs.NumberField.NumberFieldValuationSubmoduleEq
public import Proofs.Galois.GaloisNumberFieldIdealMem2
public import Proofs.NumberField.NumberFieldValuationAlgHomEqZero
public import Proofs.Finset.FinsetSumEq11
public import Proofs.NumberField.NumberFieldValuationIdealEq6
public import Proofs.Valuation.ValuationMatrixDetEq14
public import Proofs.NumberField.NumberFieldValuationMatrixEq5
public import Proofs.NumberField.NumberFieldValuationMatrixEq6
public import Proofs.Matrix.MatrixDetLogEq3
public import Proofs.Galois.GaloisNumberFieldRingHomEq
public import Proofs.Galois.GaloisNumberFieldPlaceEq2
public import Proofs.Galois.GaloisNumberFieldPlaceEq3
public import Proofs.NumberField.NumberFieldValuationFinrankIff
public import Proofs.Galois.GaloisNumberFieldValuation
public import Proofs.Galois.GaloisIntermediateFieldNumberField36

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472

def auxDef_5837 : ℕ → ℕ :=
  auxDef_8008 (auxDef_9245 (IntermediateFieldMvpolyNs51.auxDef_10407 auxDef_9888) AuxNs2154.auxDef_3344
    IntermediateFieldMvpolyNs67.auxDef_7805)

def auxDef_13638 (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  auxDef_10187 (auxDef_2302 AuxNs279.auxDef_12750 AuxNs3106.auxDef_3957 auxDef_5837 fun b => aux_sym_10288 (auxDef_7229 b))
    (fun b m => 2 * auxDef_7485 auxDef_7229 aux_sym_7575 b m) d n

theorem aux_decl_767 : AuxNs4039 :=
  aux_lem_25505 aux_lem_6534 AuxNs5246.aux_lem_20314 aux_lem_18180 (aux_lem_25725 aux_lem_14802 aux_lem_1744 aux_lem_4576 aux_lem_24051 aux_lem_14693)
    aux_lem_8245 aux_lem_14578 aux_lem_10732 aux_lem_29673 aux_lem_25187

theorem aux_lem_14778 : AuxNs4698 AuxNs279.auxDef_12750 AuxNs3049 := fun _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
  AuxNs279.aux_nonempty_lem_87 aux_lem_28497 aux_lem_7820 aux_lem_19055 aux_lem_3140 aux_sym_4325 aux_lem_16790 hG S hd hX
    hdb hrel

theorem aux_lem_30426 : AuxNs4698 (IntermediateFieldMvpolyNs51.auxDef_10407 auxDef_9888) numberFieldFinrankDef_95 := fun _ hG =>
  IntermediateFieldMvpolyNs51.aux_lem_10113 aux_lem_11973 aux_lem_19055 aux_lem_7820 aux_lem_3140 aux_lem_30680
    (fun G _ h => aux_lem_18119 G h) hG

theorem aux_lem_28751 : AuxNs4698 AuxNs2154.auxDef_3344 mvpolyOptionDef_21 := by
  intro G hG X b s Θ 𝒟 v j hX aux_sym_8090 hΘ aux_sym_8921 aux_sym_6589 h₁ h₂
  obtain ⟨P₀, hP₀, hs, h_step_22719⟩ :=
    AuxNs2154.mvpoly_option_ne_zero_of_poly_lem aux_lem_7820 aux_lem_19636 aux_lem_16790 v hX aux_sym_8090 hΘ aux_sym_8921 aux_sym_6589
  obtain ⟨P, hPs, h_step_31703, hn, hj⟩ := AuxNs2154.mvpoly_aeval_ne_zero_of_derivation_lem_2 aux_lem_17414 𝒟.D v j h₁ h₂ hX P₀ hP₀ hs h_step_22719
  exact ⟨P, AuxNs2154.aux_lem_30828 hX hPs (hG b), h_step_31703, hn, hj⟩

theorem aux_lem_30902 {aux_sym_10288 : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ} (hV : AuxNs3934 aux_sym_10288 aux_sym_7575) (d n : ℕ) :
    aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (auxDef_13638 aux_sym_10288 aux_sym_7575 d n) :=
  aux_lem_25307 hV aux_lem_14778 (fun _ hG => AuxNs3106.aux_lem_28951 aux_lem_11973 hG)
    (aux_lem_23743 aux_lem_30426 aux_lem_28751
      (IntermediateFieldMvpolyNs67.aux_lem_23799 aux_lem_7820 aux_lem_19636 aux_lem_16790 fun _ => le_rfl))
    aux_decl_767 d n

end aux_sym_5167.aux_sym_10678.AuxNs239
