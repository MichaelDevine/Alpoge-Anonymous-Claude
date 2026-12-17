import Proofs.Scheme.SchemeNumberField
import Proofs.Scheme.SchemeNumberFieldMvpolyIff
import Proofs.NumberField.NumberFieldLocalRingLocalization
import Proofs.NumberField.NumberFieldMvpolyRingHom7
import Proofs.General.AlgHomNonempty
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq4
import Proofs.Matrix.MatrixLinearMapSubgroupEq
import Proofs.Matrix.MatrixLinearMapLocalRingMem
import Proofs.Scheme.SchemeNumberFieldMatrixEq
import Proofs.Scheme.SchemeLocalRingAlgHom

namespace AuxNs4304

open SchemeGaloisNs

theorem aux_lem_32008 : numberFieldDef_135 := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => aux_sym_2005 K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) := ne_of_prime_lem_3 hr aux_lem_27156 aux_lem_5480 aux_lem_12552
    (aux_lem_2018 hr.two_le) (aux_lem_32981 hr.two_le) aux_lem_17037
    (aux_lem_23498 hr.two_le) aux_lem_20356 K A w
  obtain ⟨E⟩ : Nonempty (AuxNs79 w) := (AuxNs372.aux_nonempty_lem_14 w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, aux_lem_4587 φ, ⟨φ⟩⟩

end AuxNs4304
