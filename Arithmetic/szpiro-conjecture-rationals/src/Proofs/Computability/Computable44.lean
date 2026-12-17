import Proofs.General.AuxLemmas499
import Proofs.General.AuxLemmas282
import Proofs.MvPolynomial.MvpolyPolyMatrixIff
import Proofs.WittVector.WittMvpolyPolyEq19
import Proofs.WittVector.WittNumberFieldDerivation
import Proofs.NumberField.NumberFieldMvpolyPoly12
import Proofs.Polynomial.PolyMatrixFinrankEq2
import Proofs.NumberField.NumberFieldMvpolyPolyLe12
import Proofs.NumberField.NumberFieldPlaceMvpolyLe21
import Proofs.WittVector.WittMvpolyPoly22
import Proofs.Computability.Computable34
import Proofs.Computability.Computable29
import Proofs.NumberField.NumberFieldMvpolyPolyDefs4
import Proofs.General.AuxLemmas255
import Proofs.Computability.Computable23
import Proofs.Computability.Computable37

namespace aux_sym_5167.D
open E

theorem aux_lem_1169 : wittPrimeDef_9 := aux_lem_5446 (of_coeff_lem_7 aux_lem_28977 of_coeff_lem_3)

def auxDef_13742 (aux_sym_8218 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  auxDef_4765 (auxDef_7748 (auxDef_14258 auxDef_8448) aux_sym_8218) (auxDef_9253 (auxDef_10309 auxDef_8448) auxDef_6623)
    (auxDef_10293 auxDef_8448)

theorem aux_lem_12411 {aux_sym_8218 : ℕ → ℕ → ℕ → ℕ} (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218) : wittNumberFieldMvpolyDef_13 (auxDef_13742 aux_sym_8218) :=
  aux_lem_17539 (aux_lem_6818 aux_lem_23721) hq (fun h2 hr hs => aux_lem_30315 h2 hr hs)
    (aux_lem_19264 aux_lem_19160 aux_lem_29557 aux_lem_29023 aux_lem_23543 aux_lem_7209)

def auxDef_10246 (aux_sym_8218 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := aux_sym_3344 aux_sym_9577 aux_sym_10515 (auxDef_13742 aux_sym_8218)

theorem aux_lem_31201 {aux_sym_8218 : ℕ → ℕ → ℕ → ℕ} (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218) : aux_sym_2011 (auxDef_10246 aux_sym_8218) :=
  aux_lem_23953 aux_lem_1948 aux_lem_2367 (aux_lem_12411 hq) aux_lem_1169 aux_lem_19366

theorem aux_lem_29414 {aux_sym_8218 : ℕ → ℕ → ℕ → ℕ} (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218) : auxDef_3550 :=
  fun a N d => ⟨_, aux_lem_31201 hq a N d⟩

theorem computable_lem_474 : Computable aux_sym_9577 :=
  AuxNs377.aux_lem_16319.2 _ _ aux_sym_5792.aux_lem_32065 AuxNs377.aux_lem_16319.1

def computableDef_91 : Prop := ∀ aux_sym_8218 : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => aux_sym_8218 q.1 q.2.1 q.2.2) →
  Computable (fun q : ℕ × ℕ × ℕ => auxDef_13742 aux_sym_8218 q.1 q.2.1 q.2.2)

theorem of_computable_lem_46 {aux_sym_8218 : ℕ → ℕ → ℕ → ℕ} (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218) (hc : computableDef_91)
    (h_step_16795 : Computable (fun q : ℕ × ℕ × ℕ => aux_sym_8218 q.1 q.2.1 q.2.2)) : computableDef_102 :=
  of_computable_lem_52 aux_lem_28651 computable_lem_474 (AuxNs377.aux_lem_6262 AuxNs377.aux_lem_13508 AuxNs377.aux_lem_6421) (hc aux_sym_8218 h_step_16795) aux_lem_1948
    aux_lem_2367 (aux_lem_12411 hq) aux_lem_1169 aux_lem_19366

theorem aux_lem_22491 {aux_sym_8218 : ℕ → ℕ → ℕ → ℕ} (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218) : AuxNs3704.auxDef_7997 :=
  AuxNs3704.aux_lem_5397 (aux_lem_29414 hq)

theorem of_computable_lem_29 {aux_sym_8218 : ℕ → ℕ → ℕ → ℕ} (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218) (hc : computableDef_91)
    (h_step_16795 : Computable (fun q : ℕ × ℕ × ℕ => aux_sym_8218 q.1 q.2.1 q.2.2)) : AuxNs3704.computableDef_160 :=
  AuxNs3704.aux_lem_15009 (of_computable_lem_46 hq hc h_step_16795)

end aux_sym_5167.D
