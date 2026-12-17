import Proofs.Derivation.DerivationMvpolyPoly21
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq4
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal19

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_7646.BirationalCaseInternal aux_sym_7646.FieldCaseInternal aux_sym_7646.GeneralTypeCaseInternal AuxNs5267.aux_sym_2504.J

namespace aux_sym_7646.G

theorem aux_lem_16154 : AuxStruct148 → AuxNs1492 := by
  intro _ N K _ 𝓘 T h
  classical
  have ex : ∀ J : Ideal (aux_sym_123 N K), ∃ J', (∃ I ∈ 𝓘, AuxNs164 K I J) → J' ∈ 𝓘 ∧ AuxNs164 K J' J := fun J => by
    by_cases q : ∃ I ∈ 𝓘, AuxNs164 K I J
    · exact q.imp fun _ k _ => k
    · exact ⟨J, fun k => (q k).elim⟩
  choose c hc using ex
  refine ⟨T.image c, Finset.card_image_le, fun I m => ?_⟩
  obtain ⟨J, t, b⟩ := h I m
  obtain ⟨k, R₂, _, _, y, y', g, g'⟩ := hc J ⟨I, m, b⟩
  obtain ⟨R, _, _, x, x', f, f'⟩ := b
  obtain ⟨φ⟩ := B.aux_sym_5021.aux_sym_369 f' g'
  rw [IntermediateFieldMvpolyNs52.aux_sym_3817] at f g
  exact ⟨c J, Finset.mem_image_of_mem c t, k, R₂, _, _, _, y, IntermediateFieldMvpolyNs52.aux_sym_192 φ f, g⟩

end aux_sym_7646.G
