import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.Matrix.MatrixDetTrace40

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open aux_sym_6671 K

theorem aux_eq_lem_6529 {D : AuxStruct54} {R : ℕ} (hs : aux_sym_2788 D R) :
    aux_sym_6662 (A 99 R) fun z : aux_sym_3583 D.n ℝ => z ∈ aux_sym_8060 D.L ∧ N.aux_sym_5344 D z = N.aux_sym_5344 D D.y₀ := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 hs.1
  have : aux_sym_4596 (aux_sym_10768 hs.1) D 0 := ⟨hs⟩
  exact aux_lem_13881 (aux_sym_10768 hs.1) 99

theorem aux_lem_16917 {F : ℕ → ℕ} (g : AuxStruct114 F) : aux_sym_3416 (aux_sym_8270 F) := fun D R b hs l => by
  have B : aux_sym_6058 (A 99 R) := (aux_sym_10768 hs.1).aux_sym_8675 99
  have c : aux_decl_368 ℝ (aux_sym_3583 D.n ℝ) ≤ A 99 R := by
    show Fintype.card (Fin D.n × Unit) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact hs.2.1.1.trans (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 99 R)
  obtain ⟨-, w⟩ := aux_le_lem_6270 B c (aux_eq_lem_6529 hs) (x := D.y₀) ⟨D.mem, rfl⟩
  have fin : {z ∈ aux_sym_8060 D.L | N.aux_sym_5344 D z = N.aux_sym_5344 D D.y₀}.Finite := aux_sym_6671.R.aux_sym_818 D.mem
  have k := (w fin.countable).2
  have e : A 5 (A 99 R) = A 104 R := by unfold A; rw [← Function.iterate_add_apply]
  rw [e] at k
  exact k.trans ((K.aux_sym_4136 g (n := 12) (by norm_num) R).trans ((J.aux_lem_28344 g (by norm_num) R).trans l))

end aux_sym_4729.aux_sym_3388
