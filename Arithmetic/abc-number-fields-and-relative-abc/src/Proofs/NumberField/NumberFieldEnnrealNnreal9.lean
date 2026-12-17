import Proofs.Measure.MeasureIntegralNumberField8
import Proofs.Measure.MeasureIntegralNumberFieldEq3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6669
variable {A : AuxStruct6}

theorem aux_lem_30236 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : AuxNs3783 y 1 R) (hz : AuxNs3783 z 1 R) (i : ℤ) :
    (AuxNs2030.auxDef_12078 R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      ennrealNnrealFinsetDef_2 A ℓ y z R i := by
  have h := hy.aux_lem_27740 one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [AuxNs2030.AuxNs6153.index, AuxNs2030.AuxNs1293.aux_eq_lem_1751, AuxNs2030.AuxNs1293.finset_eq_lem_117, ennrealNnrealFinsetDef_2, h, AuxNs278.conv]

end AuxNs6669

theorem aux_lem_11697 (aux_sym_5647 : AuxNs2030.AuxNs1293) : AuxNs6669 := by
  intro A ℓ y z R hy hz
  have hy' : AuxNs3783 y 1 R := aux_iff_lem_984.2 hy
  have hz' : AuxNs3783 z 1 R := aux_iff_lem_984.2 hz
  rw [aux_sym_5647 A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [AuxNs6669.aux_lem_30236 ℓ hy' hz' i]

end aux_sym_5167.aux_sym_10058.AuxNs263.Box
