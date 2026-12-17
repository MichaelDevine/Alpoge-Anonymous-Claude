import Proofs.General.AuxLemmas707
import Proofs.PowerSeries.PowerSeriesFinsetCoeff4
import Proofs.Finset.FinsetSumLe5
import Proofs.PowerSeries.PowerSeriesLaurentAlgHomLe
import Proofs.PowerSeries.PowerSeriesFinsetCoeffEqZero

noncomputable section

open scoped LaurentSeries
open PowerSeries Finset
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93

open PowerSeriesFinsetNs FinsetSumNs PowerSeriesLaurentNs10 AuxNs4643

private theorem aux_le_lem_6661 (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    unfold ex
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

theorem aux_lem_874 : auxDef_296 := by
  intro hS _ R _ ν a s t y z Φ ha aux_sym_10975 hat h_step_31800 h_step_16890 hΦ h_step_23270 hy hz
  obtain ⟨W, V, hWV, aux_sym_6200, h_step_30767, h_step_29327⟩ := power_series_laurent_eq_of_alg_hom_lem hΦ
  have hΦs : auxDef_8378 (1 : Rˣ)⁻¹ Φ.symm := (((hS.aux_sym_7914 R).2 1).2 Φ hΦ).1
  have h_step_29503 : ∀ m < -(a : ℤ), (single (-(a : ℤ)) (1 : R) : R⸨X⸩).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne hm.ne]
  have hy' := hΦs (-(a : ℤ)) _ h_step_29503
  rw [← h_step_23270, AlgEquiv.symm_apply_apply] at hy'
  obtain ⟨h_step_32917, hya⟩ := hy'
  simp only [inv_one, one_zpow, Units.val_one, one_mul] at hya
  set E : PowerSeries R := PowerSeries.mk fun k => y.coeff ((k : ℤ) - a) with h_step_41183
  have h_step_40408 : y = single (-(a : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R E := by
    ext m
    rw [laurent_coeff_of_power_series_lem]
    split_ifs with hm
    · rw [h_step_41183, PowerSeries.coeff_mk]
      congr 1
      omega
    · exact h_step_32917 m (by omega)
  have h_step_38690 : single (a : ℤ) 1 * y = HahnSeries.ofPowerSeries ℤ R E := by
    rw [h_step_40408, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have h_step_1626 : Φ (HahnSeries.ofPowerSeries ℤ R E) = HahnSeries.ofPowerSeries ℤ R (W ^ a) := by
    rw [← h_step_38690, map_mul, h_step_30767 a, h_step_23270, mul_right_comm, HahnSeries.single_mul_single]
    simp
  have heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k) := fun n => by
    rw [← laurent_coeff_mem_of_power_series_lem hΦ h_step_30767 E n, h_step_1626, HahnSeries.ofPowerSeries_apply_coeff]
  have hE : ∀ k, ν (coeff k E) ≤ 2 ^ (s * (s + 1)) * ((2 : ℝ) ^ s) ^ k := by
    intro k
    rw [h_step_41183, PowerSeries.coeff_mk]
    have h1 := hy.2 (k + s - a)
    have hcast : (((k + s - a : ℕ) : ℤ) - s) = (k : ℤ) - a := by omega
    rw [hcast] at h1
    refine h1.trans ?_
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : k + s - a + 1 ≤ (s + 1) + k := by omega
    calc s * (k + s - a + 1) ≤ s * ((s + 1) + k) := Nat.mul_le_mul_left _ this
      _ = s * (s + 1) + s * k := by ring
  have aux_sym_9572 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have aux_sym_5102 := le_of_power_series_coeff_lem ν h_step_31800 ha hat h_step_16890 aux_sym_9572 (one_le_pow₀ (by norm_num)) aux_sym_9572 aux_sym_6200 hE heq
  set K : ℝ := 32 * a ^ 2 * ((2 : ℝ) ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s with h_step_23840
  have hK : 0 < K := by positivity
  have aux_sym_7917 := coeff_le_lem_36 ν h_step_31800 (r := 1 / K) (by positivity) hWV aux_sym_6200 aux_sym_5102
  have hsS : s ≤ ex^[6] s := aux_le_lem_6661 6 s
  have h_step_36245 := (hΦ (-(s : ℤ)) z hz.1).1
  refine ⟨fun n hn => h_step_36245 n (by omega), fun w => ?_⟩
  by_cases hm : (w : ℤ) - (ex^[6] s : ℕ) < -(s : ℤ)
  · rw [h_step_36245 _ hm, map_zero]
    positivity
  replace hm := not_lt.mp hm
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (w : ℤ) - (ex^[6] s : ℕ) = (p : ℤ) - s := ⟨((w : ℤ) - (ex^[6] s : ℕ) + s).toNat, by omega⟩
  have h_step_38512 : p ≤ w := by omega
  rw [coeff_sum_eq_of_laurent_lem_4 hΦ z hz.1 (lt_add_one _), hp]
  have h_step_5219 : ∑ n ∈ Ico (-(s : ℤ)) ((p : ℤ) - s + 1), z.coeff n * (Φ (single n 1)).coeff ((p : ℤ) - s) =
      ∑ q ∈ range (p + 1), z.coeff ((q : ℤ) - s) * (Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s) := by
    symm
    refine Finset.sum_nbij' (fun q : ℕ => (q : ℤ) - s) (fun n => (n + s).toNat) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_range, mem_Ico] at hq ⊢
      omega
    · intro n hn
      simp only [mem_range, mem_Ico] at hn ⊢
      omega
    · intro q _
      simp
    · intro n hn
      simp only [mem_Ico] at hn
      omega
    · intro q _
      rfl
  have h_step_12338 : ∀ q ≤ p, ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s)) ≤ 2 ^ (q + s) * K ^ (p - q) := by
    intro q hq
    have aux_sym_5406 : ∀ j ≤ q + s, ∀ P : PowerSeries R, (∀ n, ν (coeff n P) ≤ 2 ^ j / (1 / K) ^ n) →
        ν (coeff (p - q) P) ≤ 2 ^ (q + s) * K ^ (p - q) := by
      intro j hj P hP
      refine (hP _).trans ?_
      rw [one_div, inv_pow, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    by_cases hqs : s ≤ q
    · have hn : ((q : ℤ) - s) = ((q - s : ℕ) : ℤ) := by omega
      rw [hn, h_step_30767, laurent_coeff_of_power_series_lem]
      simp only [show ((q - s : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - ((q - s : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact aux_sym_5406 (q - s) (by omega) _ fun n => (aux_sym_7917 (q - s) n).1
    · have hn : ((q : ℤ) - s) = -((s - q : ℕ) : ℤ) := by omega
      rw [hn, h_step_29327, laurent_coeff_of_power_series_lem]
      simp only [show -((s - q : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - -((s - q : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact aux_sym_5406 (s - q) (by omega) _ fun n => (aux_sym_7917 (s - q) n).2
  rw [h_step_5219]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans ?_
  refine (Finset.sum_le_sum fun q hq => ?_).trans ((sum_le_lem_318 s a p aux_sym_10975).trans ?_)
  · have hq' : q ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hq)
    refine (map_mul_le_mul ν _ _).trans ?_
    have h1 : ν (z.coeff ((q : ℤ) - s)) ≤ 2 ^ (s * (q + 1)) := hz.2 q
    have h2 := h_step_12338 q hq'
    calc ν (z.coeff ((q : ℤ) - s)) * ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s))
        ≤ 2 ^ (s * (q + 1)) * (2 ^ (q + s) * K ^ (p - q)) :=
          mul_le_mul h1 h2 (apply_nonneg _ _) (by positivity)
      _ = _ := by rw [h_step_23840]; ring
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
