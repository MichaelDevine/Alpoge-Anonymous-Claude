import Proofs.MvPolynomial.MvpolyZmodPrime3
import Proofs.General.AuxLemmas1307
import Proofs.NumberField.NumberFieldCard4
import Proofs.General.AuxLemmas1303
import Proofs.Measure.MeasurableMeasureZmodEq3
import Proofs.Measure.MeasureZmodPrimeDefs12
import Proofs.Topology.ZmodPrimeTendsto3
import Proofs.Topology.FilterNnrealLt
import Proofs.MvPolynomial.MvpolyAlgHomPrime10
import Proofs.MvPolynomial.MvpolySubmodulePrime21
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero6
import Proofs.Finset.FinsetSumEq18
import Proofs.MvPolynomial.MvpolySubmodulePrime23
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem11
import Proofs.MvPolynomial.MvpolySubmodulePrime20
import Proofs.WittVector.WittMvpolySubmodule117
import Proofs.WittVector.WittMvpolySubmodule100
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.NumberField.NumberFieldMvpolyCoeff
import Proofs.WittVector.WittNumberFieldMvpoly73
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7
import Proofs.NumberField.NumberFieldPolyFinsetLe6
import Proofs.NumberField.NumberFieldMvpolyFinsetLe8
import Proofs.NumberField.NumberFieldPlaceFinrank66
import Proofs.NumberField.NumberFieldMvpolyFinrank131
import Proofs.NumberField.NumberFieldFinrankRingHomLe3
import Proofs.NumberField.NumberFieldPlaceFinrankLe92
import Proofs.NumberField.NumberFieldIdealLogEq3
import Proofs.NumberField.NumberFieldIdealLogEq2
import Proofs.MvPolynomial.Mvpoly43
import Proofs.MvPolynomial.Mvpoly44
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyRingHomDefs2
import Proofs.MvPolynomial.MvpolyPrimeAeval
import Proofs.MvPolynomial.MvpolyPrimeFinsetEq8
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe19
import Proofs.General.NnrealCardLe
import Proofs.Topology.FilterNnrealSumLe3
import Proofs.Finset.ExpLogNnreal5
import Proofs.Topology.PrimeFilterNnrealLe5
import Proofs.Topology.PrimeFilterNnrealLe6
import Proofs.Metric.DistNnrealFinsetLe9
import Proofs.Topology.FilterNnrealFinset
import Proofs.Prime.PrimeLogFinsetLe14
import Proofs.General.AuxLemmas1393
import Proofs.General.AuxLemmas1370
import Proofs.MvPolynomial.Mvpoly46
import Proofs.WittVector.WittMvpolySubmodule107
import Proofs.MvPolynomial.MvpolyLogNnreal3
import Proofs.WittVector.WittMvpolySubmoduleMem28
import Proofs.WittVector.WittMvpolyRingHom45
import Proofs.WittVector.WittMvpolySubmodule106
import Proofs.WittVector.WittMvpolySubmoduleEq54
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe20
import Proofs.General.AuxLemmas1396
import Proofs.General.AuxLeLemmas156

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxStruct14
open E aux_sym_4249 MvPolynomial
open E.AuxNs5223

theorem card_le_lem_276 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (auxDef_1121 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (auxDef_12142 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ aux_sym_1369 k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h_step_45654 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have aux_sym_9233 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have h_step_36873 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have h_step_54237 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have h_step_10197 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [aux_sym_1369, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end aux_sym_5167.AuxStruct14

end

end

namespace aux_sym_5167.AuxStruct14
open E aux_sym_349 E.AuxNs6786

theorem aux_lem_6451 {y c a b j : ℕ} (ha : AuxNs1162 0 y c a) (hb : b ≤ 2 ^ j) :
    AuxNs1162 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end aux_sym_5167.AuxStruct14
