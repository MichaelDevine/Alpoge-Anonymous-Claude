import Proofs.General.AuxLemmas1068
import Proofs.MvPolynomial.MvpolyLinIndepLinearMap
import Proofs.IntermediateField.IntermediateFieldDerivationPoly29
import Proofs.IntermediateField.IntermediateFieldIdealLocalRing
import Proofs.MvPolynomial.Mvpoly38
import Proofs.MvPolynomial.MvpolyComplexAeval6
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNeZero2
import Proofs.General.AuxLemmas1048
import Proofs.Scheme.SchemeSheafIntermediateFieldMem2
import Proofs.Submodule.SubmoduleIdealLocalRing6
import Proofs.Submodule.SubmoduleIdealLocalRing8
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleNeZero3
import Proofs.Kaehler.KaehlerMatrixDetEq
import Proofs.Kaehler.KaehlerSubmoduleLinearMapEq
import Proofs.Finset.FinsetMod24
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler23
import Proofs.Valuation.ValuationIdealLocalRing2
import Proofs.General.AuxExistsLemmas
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly117
import Proofs.NumberField.NumberFieldDerivationMvpolyMem3
import Proofs.Derivation.DerivationMvpolyPolyNeZero4
import Proofs.Derivation.DerivationMvpolyFinsetEq9

namespace aux_sym_5167.AuxNs4873

open V.aux_sym_956 AuxNs5782

theorem aux_sym_217 : AuxNs345 := aux_lem_22466 aux_lem_4149 (le_refl 16)

theorem aux_lem_9952 : numberFieldRingHomDef_3 :=
  aux_lem_20840 aux_lem_2389 aux_lem_19259 aux_lem_22658

theorem aux_sym_6385 : auxDef_12534 := aux_lem_30183 aux_lem_24875
  (aux_lem_19547 aux_lem_13952 aux_lem_2518 aux_lem_4115
    aux_lem_7594 aux_lem_5614 aux_lem_8181) aux_lem_9952

theorem aux_lem_28438 (h : AuxNs164 fun n => ack 9 (n + 1)) :
    (AuxNs1889 ∧ AuxNs5216 ∧ AuxNs5459 ∧ AuxNs309) ∧ aevalDef_24 fun g => ack 21 (g + 5) := by
  obtain ⟨field, point, image⟩ := aux_lem_12265 aux_lem_4149 (by norm_num : 9 ≤ 16) le_rfl
    (aux_lem_10843 _ (fun _ => ack_pos _ _) h)
  exact ⟨⟨fun g M X hM hX gen => field g M X hM hX fun _ => aux_sym_6385 M X gen,
    fun g M hM F _ _ y hy => (point g M hM F y hy).imp_right fun ⟨X, a, b, c, d, e⟩ =>
      ⟨X, a, b, c, d, fun gen => e (aux_sym_6385 M X gen)⟩,
    AuxNs5465 aux_lem_9952 (aux_lem_27514 AuxNs5459.aux_sym_6796 aux_lem_9952)
      (aux_lem_29442 AuxNs5459.aux_sym_785 aux_lem_9952) _ point,
    image (aux_lem_6449 aux_lem_18667 aux_lem_19259) aux_sym_6385⟩, point⟩

theorem aux_sym_7810 : ∃ (M g : ℕ) (X : AuxNs228.AuxNs2966 M), 0 < X.n ∧ M ≤ g ∧ X.AuxNs32 g ∧ IsGeneralTypeInternal ℚ X.K X.n :=
  aux_le_lem_7986 (aux_lem_6449 aux_lem_18667 aux_lem_19259) aux_lem_1729
    aux_lem_10994

end aux_sym_5167.AuxNs4873
