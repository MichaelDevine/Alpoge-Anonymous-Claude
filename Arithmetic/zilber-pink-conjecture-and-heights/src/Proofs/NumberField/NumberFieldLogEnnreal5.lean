import Proofs.NumberField.NumberFieldLogEnnreal6
import Proofs.Measure.MeasureIntegralFilterIff2
import Proofs.Measure.MeasureIntegralFilterEq8

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4771
variable {A : AuxStruct6}

theorem aux_lem_14852 (good : AuxNs1382) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.AuxNs457 (Y j) ∧ A.AuxNs457 (Z j)) (i : ℤ) : AuxNs6153.aux_sym_8606 (auxDef_12078 r Y Z i) := by
  have aux_sym_8036 : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold auxDef_12078 AuxNs278.conv
  rw [← Finset.sup'_eq_sup aux_sym_8036]
  exact Finset.sup'_induction aux_sym_8036 _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1

theorem finset_sum_mem_of_log_lem (good : AuxNs1382) (aux_sym_5647 : AuxNs1293) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.aux_sym_139 ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((aux_lem_14852 good (fun _ => ⟨aux_sym_10730.2 _, aux_sym_403.2 _⟩) i).fin.of_log_lem
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [aux_sym_5647 A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

end AuxNs4771

open AuxNs4771 in
theorem aux_lem_20290 (good : AuxNs1382) (aux_sym_3116 : logFinsetSumDef_8) (aux_sym_5647 : AuxNs1293) : AuxNs4771 := by
  intro A y z δ R hδ hR aux_sym_10730 aux_sym_403 hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.aux_eq_lem_10484 hδ le_rfl
  obtain ⟨aux_sym_5944, hz'⟩ := hz.aux_eq_lem_10484 hδ le_rfl
  obtain ⟨q, hq, h_step_40890⟩ := log_le_lem_560 ((one_le_div hδ).2 hR)
  have h_step_18200 := aux_sym_3116 A hY aux_sym_5944 hq (hy'.trans hz'.symm) (fun _ => ⟨aux_sym_10730.2 _, aux_sym_403.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have h_step_15184 := mul_le_mul_of_nonneg_left h_step_18200 hδ.le
  simp only [(finset_sum_mem_of_log_lem good aux_sym_5647 hδ aux_sym_10730 aux_sym_403 hy hz hw).tsum_eq, hy.aux_lem_27740 hδ hz]
  simp only [AuxNs278.conv, mul_sub, mul_add] at h_step_15184
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
