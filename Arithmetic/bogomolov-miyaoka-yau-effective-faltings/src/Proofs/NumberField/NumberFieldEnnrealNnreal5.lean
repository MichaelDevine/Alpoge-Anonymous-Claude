import Proofs.Measure.MeasureIntegralNumberField4
import Proofs.Measure.MeasureIntegralNumberFieldEq
import Proofs.NumberField.NumberFieldLogEnnreal5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030

namespace AuxNs1010
variable {A : AuxStruct6}

theorem aux_lem_24999 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) (hz : aux_sym_10033.AuxNs2652 z R)
    (i : ℤ) : ennrealNnrealFinsetDef_2 A ℓ y z R i =
      (auxDef_12078 R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (aux_iff_lem_984.2 hy).aux_lem_27740 one_pos (aux_iff_lem_984.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [ennrealNnrealFinsetDef_2, AuxNs6153.index, AuxNs1293.aux_eq_lem_1751, AuxNs1293.finset_eq_lem_117, h, AuxNs278.conv]

end AuxNs1010

open AuxNs1010 in
theorem aux_lem_16632 (good : AuxNs2030.AuxNs1382) : AuxNs1010 := by
  intro A y z R i aux_sym_10730 aux_sym_403 hy hz
  have hg := AuxNs4771.aux_lem_14852 good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨aux_sym_10730.2 _, aux_sym_403.2 _⟩) i
  simp only [aux_lem_24999 _ hy hz]
  exact ⟨hg.fin.aux_lem_149, hg.fin.aux_lem_247⟩

end aux_sym_5167.aux_sym_10058.AuxNs263.Box

