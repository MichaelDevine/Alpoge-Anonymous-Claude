module
public import Proofs.General.AuxLemmas686
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe39
public import Proofs.Sheaf.SheafNumberFieldPlaceLe
public import Proofs.NumberField.NumberFieldMvpolySubmodule8
public import Proofs.Ideal.IdealRingHomSubalgebra
public import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom4
public import Proofs.Scheme.SchemeSheafSubmodule3
public import Proofs.Kaehler.KaehlerMatrixDet2
public import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero
public import Proofs.Sheaf.SheafNumberFieldMvpolyEq
public import Proofs.Scheme.SchemeNumberFieldMvpoly8
public import Proofs.Scheme.SchemeSheafIntermediateFieldEq5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldEq
public import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq10
public import Proofs.Scheme.SchemeSheafKaehlerEq5
public import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLt2
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq15
public import Proofs.General.AuxLemmas677
public import Proofs.Scheme.SchemeSheafKaehlerEq4
public import Proofs.Computability.Computable53
public import Proofs.Scheme.SchemeSheafNumberFieldEq3
public import Proofs.Sheaf.SheafNumberFieldMvpoly2
public import Proofs.Scheme.SchemeSheafNumberField6
public import Proofs.Scheme.SchemeSheafDerivationEq2
public import Proofs.General.AuxLemmas731
public import Proofs.Scheme.SchemeSheafDerivation3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_11761 {G : ℕ → ℕ} (h₀ : aux_sym_8606 G) (aux_sym_8186 : AuxNs5983 G AuxNs32.AuxNs263) :
    (AuxNs2660.auxDef_12794 (aux_sym_1727^[3] G) → auxDef_12152 (aux_sym_1727 (aux_sym_1727^[3] G))) ∧
      (AuxNs2660.auxDef_3132 (aux_sym_1727^[3] G) → auxDef_4006 (aux_sym_1727 (aux_sym_1727^[3] G))) := by
  have top := aux_sym_8186 _ (h₀.aux_sym_4452 0 3)
  have three : aux_sym_1727^[0 + 3] G = aux_sym_1727 (aux_sym_1727^[2] G) := Function.iterate_succ_apply' aux_sym_1727 2 G
  have both := aux_lem_25870 aux_lem_2267 aux_lem_1652 (h₀.aux_sym_9103 2)
  rw [← three] at both
  exact aux_lem_30726 aux_lem_2308 (aux_lem_14817 aux_lem_660)
    (aux_lem_6637 (aux_lem_3063 aux_lem_33309 aux_lem_32660) aux_lem_25244
      (aux_lem_7881 (aux_lem_6649 aux_lem_23549
        aux_lem_3001 aux_lem_17589)))
    _ _ (aux_lem_10900 (h₀.aux_sym_9103 3)) top both.1 both.2

theorem aux_lem_31741 (w : computableDef_40) (e : computableDef_67) (h : AuxNs2660.AuxNs3439) : computableDef_139 := by
  have a := aux_lem_11761 w.1 fun _ h => (w.2.2 _ h).aux_sym_5867.1
  have b := aux_lem_11761 e.1 fun _ h => (e.2.2 _ h).weak.aux_sym_5867.1
  unfold AuxNs2660.AuxNs3439 AuxNs2660.auxDef_1305 AuxNs2660.auxDef_9367 at h
  unfold computableDef_139 auxDef_12763 auxDef_12424 AuxNs2660.auxDef_1305 AuxNs2660.auxDef_9367
  exact ⟨⟨aux_sym_1529 _ h.2.1, b.1 h.2.2.1⟩, aux_sym_1529 _ h.1.1, a.2 h.1.2.2.1⟩

theorem aux_lem_24942 (h : computableDef_139) : sheafNumberFieldFinrankDef_2 :=
  aux_lem_5478 (aux_lem_32938 (aux_lem_18422 aux_lem_31357
    aux_lem_13368 aux_lem_29675 aux_lem_2576 aux_lem_660 aux_lem_15098
    aux_lem_3695) aux_lem_29675 aux_lem_32660 aux_lem_25244
    aux_lem_3001) _ h.1.2

end aux_sym_5167.V.aux_sym_956
