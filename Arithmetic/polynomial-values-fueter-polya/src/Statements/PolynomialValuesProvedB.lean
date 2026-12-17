import Statements.PolynomialValues
import Proofs.General.AuxLemmas1243

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialValuesProofB

theorem aux_eq_lem_6765 : @PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking = @_root_.aux_sym_5167.AuxNs288.AuxNs3840.AuxNs3840 := rfl
theorem aux_eq_lem_1524 : @PolynomialValues.Arithmetic.Deduction.AnySector.sector = @_root_.aux_sym_5167.AuxNs288.AuxNs3954.aux_decl_645 := rfl
theorem aux_eq_lem_457 : @PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo = @_root_.aux_sym_5167.AuxNs288.AuxNs3954.DegreeTwoInternal := rfl

theorem aux_sym_1626 : PolynomialValues.Sectors = (_root_.aux_sym_5167.AuxNs288.AuxNs3954.DegreeTwoInternal ∧ _root_.aux_sym_5167.AuxNs288.AuxNs3840.AuxNs3840) := rfl

theorem aux_sym_8590 : PolynomialValues.Sectors := Eq.mpr aux_sym_1626 (⟨_root_.aux_sym_5167.AuxNs288.AuxNs3954.sector_degreeTwo, _root_.aux_sym_5167.AuxNs288.AuxNs3840.sectorPacking⟩ : _root_.aux_sym_5167.AuxNs288.AuxNs3954.DegreeTwoInternal ∧ _root_.aux_sym_5167.AuxNs288.AuxNs3840.AuxNs3840)

end PolynomialValuesProofB
