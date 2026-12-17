import Proofs.Measure.MeasureIntegralNumberField8

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs3374

theorem aux_lem_4015 (A : AuxStruct6) (P : A.aux_sym_7730) {y : A.M.F} {δ R : ℝ} (hy : AuxNs3783 y δ R) : AuxNs3783 (A.auxDef_6224 P y) δ R :=
  hy.aux_decl_211 _ _ _

theorem integral_lem (A : AuxStruct6) (P : A.aux_sym_7730) {y z : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) (hz : aux_sym_10033.AuxNs2652 z R) :
    ∫ p, |p.1 - p.2| ∂aux_sym_6440.aux_decl_825 (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        AuxStruct315.rel ((A.auxDef_6224 P (y ⊞₂ z)).step (i : ℝ)) ((A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z).step (i : ℝ)) := by
  have my : AuxNs3783 y 1 R := aux_iff_lem_984.2 hy
  have aux_sym_7331 : AuxNs3783 z 1 R := aux_iff_lem_984.2 hz
  have hw := aux_lem_4015 A P (my.box one_pos aux_sym_7331)
  have hw' := (aux_lem_4015 A P my).box one_pos (aux_lem_4015 A P aux_sym_7331)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [aux_sym_6440.integral_eq_lem_40 (by simp only [AuxStruct6.aux_eq_lem_3563, aux_sym_6440.aux_eq_lem_2289]),
    integral_finset_eq_lem_2 one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hw'.aux_sym_7862.low a (two ▸ ha)]; exact le_top))
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end AuxNs3374

open AuxNs3374 in
theorem aux_lem_11209 (step : AuxNs6520) (eq : AuxNs6669) : AuxNs3374 := by
  intro A y z R P s aux_sym_10730 aux_sym_403 hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i aux_sym_10730 aux_sym_403 hy hz
  rw [← Finset.mul_sum] at bound
  simp only [integral_lem A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end aux_sym_5167.aux_sym_10058.AuxNs263.Box
