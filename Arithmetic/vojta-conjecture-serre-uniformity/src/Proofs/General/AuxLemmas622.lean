import Proofs.Norm.TraceNorm
import Proofs.WittVector.WittMvpolyMatrix7
import Proofs.MvPolynomial.MvpolyPolyRingHom24
import Proofs.General.LogCardLe
import Proofs.NumberField.NumberFieldPlaceMvpolyLe10
import Proofs.WittVector.WittMvpolyPolyEqZero
import Proofs.WittVector.WittMvpolySubmoduleLe10
import Proofs.General.AuxLeLemmas23
import Proofs.General.AuxLeLemmas14
import Proofs.NumberField.NumberFieldMvpolyFinrankLe12
import Proofs.WittVector.WittMvpolyPoly
import Proofs.WittVector.WittMvpolyPolyEq23
import Proofs.WittVector.WittMvpolySubmodule49
import Proofs.WittVector.WittNumberFieldMvpolyLe4
import Proofs.NumberField.NumberFieldFinrankFinsetLe5
import Proofs.WittVector.WittNumberFieldMvpoly28
import Proofs.NumberField.NumberFieldFinrankFinsetLe2
import Proofs.General.AuxLeLemmas10
import Proofs.NumberField.NumberFieldMatrixDetLe7
import Proofs.NumberField.NumberFieldMvpolyExpEq
import Proofs.NumberField.NumberFieldMvpolyFinsetLe4
import Proofs.MvPolynomial.MvpolyPolyFinset5
import Proofs.WittVector.WittMvpolyPoly11
import Proofs.MvPolynomial.MvpolyPolyRingHom12
import Proofs.NumberField.NumberFieldPlaceMvpolyLe2
import Proofs.General.AuxLemmas342
import Proofs.General.AuxLemmas416
import Proofs.NumberField.NumberFieldPolyLinearMap3

namespace aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207

theorem aux_lem_9938 : AuxNs4522 :=
  ⟨AuxNs4522.aux_lem_8883, AuxNs4522.AuxNs2212, AuxNs4522.AuxNs3694,
    AuxNs4522.aux_lem_19691, AuxNs4522.aux_lem_12881, AuxNs4522.aux_lem_13313,
    AuxNs4522.aux_lem_2439, AuxNs4522.aux_lem_24118, AuxNs4522.aux_lem_6105,
    AuxNs4522.aux_lem_6098, AuxNs4522.aux_lem_17111, AuxNs4522.aux_lem_8618⟩

theorem aux_lem_22696 (a : ℕ) : mvpolyPolyIdealDef_18 a (aux_sym_217 a 6) fun _ => True := by
  have up : ∀ i j, i < j → AuxNs57 a (aux_sym_217 a i) (aux_sym_217 a j) := fun _ _ h => aux_lem_22057 aux_lem_28970 h
  have leaf : ∀ {P}, AuxNs3273 P → ∀ j, P (aux_sym_217 a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have aux_sym_6938 : ∀ b Q, aux_sym_217 a 2 (b + Q) ≤ (Q + 2) ^ aux_sym_217 a 2 b := fun b Q => by
    have := aux_lem_17180 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have s := aux_lem_9938
  have wi := aux_lem_15426 a _ _ (up 1 2 (by norm_num))
    (leaf (aux_lem_12454 AuxNs6095.aux_lem_26819 aux_lem_2367) 0)
  have st := aux_lem_2369 a _ _ (up 2 3 (by norm_num)) aux_sym_6938 wi (leaf s.algebra 1) (leaf s.short 1)
    (leaf s.aux_sym_2069 1)
  have aux_sym_9440 := aux_lem_3342 a _ _ (up 3 4 (by norm_num)) (leaf s.aux_sym_4487 2) (leaf s.aux_sym_2069 2) st
  have aux_sym_5026 := aux_lem_18748 a _ _ (up 4 5 (by norm_num)) aux_sym_9440 (leaf s.merge 3) (leaf s.aux_sym_2690 3)
    (leaf s.input 3) (leaf s.aux_sym_2069 3) (leaf s.height 3)
  have aux_sym_8154 := aux_lem_10700 a _ _ (up 0 1 (by norm_num))
  have de := aux_lem_27696 a _ _ (up 2 5 (by norm_num))
    (aux_lem_32485 a _ _ (up 1 2 (by norm_num)) aux_sym_8154)
  exact aux_lem_14093 aux_lem_29469 a _ _ (up 5 6 (by norm_num)) (leaf s.weights 4) (leaf s.base 4) de aux_sym_5026

theorem aux_lem_32999 (clear : AuxNs272.wittPrimeCoeffDef_6) (elim : aux_sym_9444.AuxNs5078) (a : ℕ) :
    mvpolyPrimeSumDef_5 a (aux_sym_217 a 3) :=
  aux_lem_3422 clear elim a _ _ (aux_lem_22057 (i := 0) aux_lem_28970)

end aux_sym_5167.V.AuxNs391
