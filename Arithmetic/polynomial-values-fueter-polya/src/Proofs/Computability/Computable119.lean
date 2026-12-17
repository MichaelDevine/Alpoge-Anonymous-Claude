import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe6
import Proofs.MvPolynomial.MvpolyPolyMatrixEq56
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe23
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq29
import Proofs.IntermediateField.IntermediateFieldValuationPolyMem7
import Proofs.IntermediateField.IntermediateFieldPolyLaurentEq4
import Proofs.IntermediateField.IntermediateFieldPolyFinrank23
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq30
import Proofs.IntermediateField.IntermediateFieldPolyLaurentEq3
import Proofs.NumberField.NumberFieldMvpolyPoly103
import Proofs.NumberField.NumberFieldMvpolyPoly104
import Proofs.Polynomial.PolyLinearMapFinsetEq
import Proofs.NumberField.NumberFieldPlaceMvpoly118
import Proofs.Norm.ComplexNormExp4
import Proofs.NumberField.NumberFieldPlaceExpLe
import Proofs.NumberField.NumberFieldValuationPolyLe20
import Proofs.NumberField.NumberFieldPolyMatrixLe12
import Proofs.Polynomial.PolyFinrankSubmodule8
import Proofs.MvPolynomial.MvpolyPolyLocalization7
import Proofs.MvPolynomial.MvpolyPolyAlgHomLe5
import Proofs.General.AuxLemmas1252
import Proofs.Polynomial.PolyEvalEq
import Proofs.Polynomial.PolyRingHomFinset11
import Proofs.Polynomial.PolyRingHomAlgHom13
import Proofs.IntermediateField.IntermediateFieldPolyRingHomInjective
import Proofs.MvPolynomial.MvpolyPolyRingHom71
import Proofs.MvPolynomial.MvpolyPolyRingHomEq42
import Proofs.MvPolynomial.MvpolyPolyIdealEq18
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq38
import Proofs.MvPolynomial.MvpolyPolyMatrixEq57
import Proofs.General.AuxLemmas1249
import Proofs.Computability.Computable118
import Proofs.Computability.Computable117
import Proofs.NumberField.NumberFieldPlaceFinsetEq3
import Proofs.NumberField.NumberFieldMod37
import Proofs.NumberField.NumberFieldFinsetSumEqZero2
import Proofs.NumberField.NumberFieldPlaceFinrank52
import Proofs.NumberField.NumberFieldPolyAlgHomLe6
import Proofs.IntermediateField.IntermediateFieldPolyFinrank24
import Proofs.IntermediateField.IntermediateFieldPolyLaurent3
import Proofs.NumberField.NumberFieldMvpolyPoly102
import Proofs.Polynomial.PolyLinearMapCoeff
import Proofs.NumberField.NumberFieldPolyMatrix31
import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe11
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly82

namespace aux_sym_5167.ComputableNs3
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs4620 AuxNs3019 AuxNs3019.AuxNs6255 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs3895

def aux_sym_6090 : ℕ → ℕ := aux_sym_1727^[22] fun b => ack (4 * b + 21) (b + 5)

theorem aux_eq_lem_16627 : aux_sym_6090 = aux_sym_1727^[7] (aux_sym_1727^[6] auxDef_10187) := by
  rw [aux_sym_6090, auxDef_10187, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

theorem computable_lem_850 : Computable aux_sym_6090 := by
  rw [aux_eq_lem_16627]
  exact AuxNs4497.computable_lem_639 aux_sym_1529
    (AuxNs4497.computable_lem_639 aux_sym_1529 (computable_lem_288 aux_sym_1529) 6) 7

theorem aux_sym_7389 : AuxNs5867 :=
  ⟨aux_lem_33009, aux_sym_723, aux_sym_8672, aux_lem_25611, aux_lem_27472, aux_sym_3642, aux_lem_17397, aux_lem_12191,
    aux_lem_23043, aux_sym_6152, aux_sym_10178, aux_lem_17587, aux_lem_4654, aux_lem_15032, aux_decl_89, aux_lem_3103,
    aux_lem_18640, aux_lem_10506, aux_lem_3651, aux_lem_11459, aux_lem_30410⟩

theorem aux_lem_23061 : aux_sym_309.AuxNs5867 :=
  ⟨aux_sym_309.aux_lem_10191, aux_sym_309.aux_lem_32710, aux_sym_309.aux_sym_10753, aux_sym_309.aux_lem_4654, aux_sym_309.aux_sym_910,
    aux_sym_309.poly_lem_41, aux_sym_309.of_poly_lem_52⟩

theorem aux_le_lem_1728 {G : ℕ → ℕ} (h : aux_sym_8606 G) (i b : ℕ) : G b ≤ aux_sym_1727^[i] G b := by simpa using h.aux_sym_4452 0 i b

section
variable {G : ℕ → ℕ} (h : aux_sym_8606 G) (frames : numberFieldPlaceMvpolyDef_14 G G)
include h frames

theorem aux_lem_10682 : AuxNs5983 (aux_sym_1727^[6] G) auxDef_8823 := fun _ hG =>
  (aux_lem_28149 ⟨h, fun b => (h.aux_sym_4452 1 5 b).trans (hG b)⟩).2 frames

theorem aux_lem_19594 : AuxNs5983 (aux_sym_1727^[6] G) numberFieldPolyFinrankDef_11 := fun _ hG =>
  ((AuxNs4497.aux_lem_20761 _ _ ⟨h.aux_sym_9103 1, fun b => by rw [← Function.iterate_add_apply]; exact hG b⟩).2
    ((aux_lem_28149 ⟨h, fun _ => le_rfl⟩).2 frames)).2

theorem aux_lem_6814 : AuxNs5983 (aux_sym_1727^[6] (aux_sym_1727^[6] G)) AuxNs5628 :=
  aux_sym_7389.aux_sym_3671 aux_lem_5960 ComputableNs2.aux_lem_28248.2 aux_lem_19426
    (aux_lem_25136 aux_lem_7890 aux_lem_4215) aux_lem_16940 (h.aux_sym_9103 6) (aux_lem_10682 h frames) (aux_lem_19594 h frames)

theorem aux_lem_25601 : AuxNs5983 (aux_sym_1727^[3] (aux_sym_1727^[2] (aux_sym_1727^[6] G))) aux_sym_309.AuxNs6311 := by
  have g := h.aux_sym_9103 6
  have fibre := aux_lem_10682 h frames
  have aux_sym_3472 := aux_lem_19594 h frames
  generalize aux_sym_1727^[6] G = H at g fibre aux_sym_3472
  have j₀ : AuxNs156 1 H (aux_sym_1727^[1] H) := ⟨g, fun _ => le_rfl⟩
  have j₁ : AuxNs156 1 (aux_sym_1727^[1] H) (aux_sym_1727^[2] H) := AuxNs4497.aux_lem_8996 g 1 1 0
  have facts := aux_lem_16940 _ _ j₀.lift
  exact aux_lem_23061.aux_decl_802 ComputableNs2.aux_lem_28248.2 aux_lem_25611
    (aux_lem_27472 aux_lem_5960 ComputableNs2.aux_lem_28248.2) aux_sym_3642 (aux_lem_17397 aux_lem_5960)
    (aux_lem_25136 aux_lem_7890 aux_lem_4215) (g.aux_sym_9103 2) (aux_sym_8672 _ _ j₁ facts (aux_sym_723 _ _ j₀.lift))
    (aux_lem_3103 aux_decl_89 _ _ j₁.lift facts (aux_lem_15032 aux_lem_19426 _ (fibre _ (aux_le_lem_1728 g 1))))
    fun _ hG => aux_sym_3472 _ fun b => (aux_le_lem_1728 g 2 b).trans (hG b)

theorem aux_lem_24020 : AuxNs5628 (aux_sym_1727^[7] (aux_sym_1727^[6] G)) := aux_lem_6814 h frames _ ((h.aux_sym_9103 6).aux_sym_4452 6 1)

theorem aux_lem_3239 : aux_sym_309.AuxNs6311 (aux_sym_1727^[7] (aux_sym_1727^[6] G)) :=
  aux_lem_25601 h frames _ fun b => by
    rw [← Function.iterate_add_apply aux_sym_1727 3 2]
    exact (h.aux_sym_9103 6).aux_sym_4452 5 2 b

theorem aux_exists_lem_573 {W : ℕ → ℕ} (fibre : auxDef_1089 W) (hW : ∀ b, W b ≤ G b) :
    ∃ G', Lift G' (aux_sym_1727^[7] (aux_sym_1727^[6] G)) ∧ auxDef_1089 G' ∧ AuxNs5628 G' :=
  ⟨aux_sym_1727^[6] (aux_sym_1727^[6] G), AuxNs156.lift (i := 0) (AuxNs4497.aux_lem_8996 (h.aux_sym_9103 6) 6 1 0),
    Integral.aux_lem_16447 fibre fun b => (hW b).trans ((aux_le_lem_1728 h 6 b).trans (aux_le_lem_1728 (h.aux_sym_9103 6) 6 b)),
    aux_lem_6814 h frames _ fun _ => le_rfl⟩
end

theorem aux_le_lem_4816 (b : ℕ) : auxDef_8637 b ≤ auxDef_10187 b := by
  have w := ComputableNs2.aux_lem_8601
  have v : ∀ b, AuxNs5844.vojtaConstInternal b ≤ ack 12 (b + 5) := fun b => by rw [AuxNs5844.vojtaConstInternal]; exact aux_le_lem_8476 b
  have d : aux_sym_8606 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((aux_lem_12342.2 b).trans (v b)).trans (ack_le_ack (by omega) le_rfl)⟩
  refine ((aux_le_lem_1728 w.1 1 b).trans (w.2 b)).trans ?_
  rw [ComputableNs2.auxDef_2228, auxDef_10187]
  exact le_trans (ack_le_ack (by omega) le_rfl) (aux_le_lem_1728 d 9 b)

theorem aux_sym_3671 : AuxNs5628 aux_sym_6090 := by
  rw [aux_eq_lem_16627]
  exact aux_lem_24020 ComputableNs2.aux_lem_20451 AuxNs2929.aux_lem_30288.1

theorem aux_decl_802 : aux_sym_309.AuxNs6311 aux_sym_6090 := by
  rw [aux_eq_lem_16627]
  exact aux_lem_3239 ComputableNs2.aux_lem_20451 AuxNs2929.aux_lem_30288.1

open AuxNs6785.AuxStruct209 in
theorem aux_decl_505 : polyDef_143 aux_sym_6090 :=
  aux_lem_31715 _ aux_sym_3671 aux_sym_4470 aux_sym_4009 aux_lem_3568 aux_sym_7107 aux_sym_5064
    aux_sym_4980 aux_lem_16642 aux_lem_2423 aux_lem_26910

theorem aux_sym_5867 : ∃ G, Lift G aux_sym_6090 ∧ auxDef_1089 G ∧ AuxNs5628 G := by
  rw [aux_eq_lem_16627]
  exact aux_exists_lem_573 ComputableNs2.aux_lem_20451 AuxNs2929.aux_lem_30288.1 aux_lem_18364 aux_le_lem_4816

theorem aux_lem_6703 : AuxNs6785.AuxNs6869.finsetCardDef_56 aux_sym_6090 :=
  have ⟨G, lift, fibre, aux_sym_5632⟩ := aux_sym_5867
  AuxNs6785.AuxNs142.aux_lem_26473 G _ lift fibre aux_sym_5632

end aux_sym_5167.ComputableNs3
