import Proofs.MvPolynomial.MvpolyAlgHomPrime10
import Proofs.NumberField.NumberFieldCard4
import Proofs.General.AuxLemmas1303
import Proofs.Measure.MeasurableMeasureZmodEq3
import Proofs.Measure.MeasureZmodPrimeDefs12
import Proofs.Topology.ZmodPrimeTendsto3
import Proofs.Topology.FilterNnrealLt
import Proofs.MvPolynomial.MvpolySubmodulePrime21
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero6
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
import Proofs.MvPolynomial.MvpolyZmodPrime3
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
import Proofs.Finset.FinsetSumEq18

namespace aux_sym_5167.aux_sym_10514.AuxNs302
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

section powers
variable {a k s : ℕ}

theorem aux_le_lem_4403 (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem aux_le_lem_6802 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := aux_le_lem_4403 k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem aux_le_lem_4229 (hk : 1 ≤ k) (hs : s ≤ a) : aux_sym_8628 k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * aux_sym_2158 k) = 4 * (k : ℝ) ^ 4 := by unfold aux_sym_2158; field_simp; ring
  have hc : aux_sym_6769 k s 1 * aux_sym_2158 k = 20 * (k : ℝ) ^ 2 * auxDef_12410 k s := by unfold auxDef_12410; field_simp
  have q := aux_le_lem_4403 k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (aux_le_lem_6802 hk hs)
  unfold aux_sym_8628
  rw [he, hc, aux_eq_lem_6606 k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end aux_sym_5167.aux_sym_10514.AuxNs302
