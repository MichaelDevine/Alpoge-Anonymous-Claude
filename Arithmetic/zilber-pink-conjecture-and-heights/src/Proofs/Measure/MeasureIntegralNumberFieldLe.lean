import Proofs.Measure.MeasureIntegralNumberField4

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6605

theorem aux_le_lem_7000 (A : AuxStruct6) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.aux_sym_139 ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem log_lem_53 (eq : AuxNs6669) (fin : AuxNs1010) {A : AuxStruct6} {y z : A.M.F} {R : ℕ} (aux_sym_10730 : A.AuxNs1526 y)
    (aux_sym_403 : A.AuxNs1526 z) (hy : aux_sym_10033.AuxNs2652 y R) (hz : aux_sym_10033.AuxNs2652 z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.aux_sym_139 ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i aux_sym_10730 aux_sym_403 hy hz).2

theorem integral_finset_eq_lem_3 {A : AuxStruct6} {y : A.M.F} {R : ℝ} (hy : AuxNs3783 y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.aux_sym_377 (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.aux_sym_377 (y.step (i * 1)) :=
  AuxNs3783.integral_lem_8 one_pos hy A.aux_sym_377 A.aux_lem_32774 A.aux_eq_zero_lem_858 (by rwa [mul_one])

theorem log_sum_le_lem_50 (merge : AuxNs2030.AuxNs4771) (sup : AuxNs3510.auxDef_3589) {A : AuxStruct6} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : aux_sym_10033.AuxNs2652 y R) (hz : aux_sym_10033.AuxNs2652 z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.aux_sym_139 ℓ y z ≤
      A.D y + A.D z - A.D (y ⊞₂ z) + 96 * R * Real.log (2 * R) := by
  have my : AuxNs3783 y 1 R := aux_iff_lem_984.2 hy
  have aux_sym_7331 : AuxNs3783 z 1 R := aux_iff_lem_984.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) aux_sym_10730 aux_sym_403 my aux_sym_7331 A.aux_sym_377 A.aux_lem_32774 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have h_step_42991 := integral_finset_eq_lem_3 my (r := R) le_rfl
  have aux_sym_7502 := integral_finset_eq_lem_3 aux_sym_7331 (r := R) le_rfl
  have h_step_23001 := integral_finset_eq_lem_3 (my.box one_pos aux_sym_7331) (r := 2 * R) (by push_cast; linarith)
  push_cast at h_step_23001
  simp only [AuxStruct6.D, h_step_42991, aux_sym_7502, h_step_23001]
  linarith

end AuxNs6605

open AuxNs6605 in
theorem aux_lem_12523 (merge : AuxNs2030.AuxNs4771) (sup : AuxNs3510.auxDef_3589) (eq : AuxNs6669)
    (fin : AuxNs1010) : AuxNs6605 := by
  intro A y z R hR aux_sym_10730 aux_sym_403 hy hz
  refine ⟨fun ℓ => aux_le_lem_7000 A ℓ y z, fun s => ?_⟩
  have hs := (log_lem_53 eq fin aux_sym_10730 aux_sym_403 hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (aux_le_lem_7000 A ℓ y z)
  have ht := log_sum_le_lem_50 merge sup hR aux_sym_10730 aux_sym_403 hy hz
  have aux_sym_5417 : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.aux_sym_139 _ y z)]
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs263.Box
