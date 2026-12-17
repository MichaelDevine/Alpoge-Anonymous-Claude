module
public import Proofs.Metric.DistLogNnrealLe23
public import Proofs.Metric.DistNnrealFinset23
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem log_le_lem_504 {N T ε : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) :
    0 ≤ N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε) ∧
      2 * (N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε)) ≤
      10 ^ 6 * N ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  have h_step_53037 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_step_3028 : √T ^ 2 = T := Real.sq_sqrt hT
  set Λ : ℝ := Real.log (100 * N * (T + 1) / ε ^ 2) with hΛ
  set R : ℝ := 10 * (√T + 1) ^ 2 / ε with hR
  have aux_sym_9572 : 1 ≤ T + 1 := by linarith
  have h_step_46152 : 0 < ε ^ 2 := by positivity
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h_step_38920 : 1 ≤ N * (T + 1) := one_le_mul_of_one_le_of_one_le hN aux_sym_9572
  have h_step_6518 : 100 ≤ 100 * N * (T + 1) / ε ^ 2 := by
    rw [le_div_iff₀ h_step_46152]
    nlinarith
  have h_step_25591 : 1 ≤ Λ := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 1 ≤ 100 * N * (T + 1) / ε ^ 2 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Λ := Real.log_le_log (Real.exp_pos 1) this
  have h_step_7674 : (√T + 1) ^ 2 ≤ 2 * (T + 1) := by nlinarith [sq_nonneg (√T - 1)]
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hε]
    nlinarith
  have h_step_31068 : R ≤ 20 * (T + 1) / ε := by
    rw [hR]
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  have h_step_31538 : (2 : ℝ) ≤ 2 * (T + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have h_step_7190 : (0 : ℝ) < N := by linarith
  have h_step_2433 : R + 2 ≤ 22 * (T + 1) / ε := by
    have : 22 * (T + 1) / ε = 20 * (T + 1) / ε + 2 * (T + 1) / ε := by ring
    linarith
  have h_step_49971 : N * (R + 2) ≤ 22 * N * (T + 1) / ε := by
    calc N * (R + 2) ≤ N * (22 * (T + 1) / ε) := mul_le_mul_of_nonneg_left h_step_2433 h_step_7190.le
      _ = 22 * N * (T + 1) / ε := by ring
  have h_step_49122 : 0 < N * (R + 2) := mul_pos h_step_7190 (by linarith)
  have hS1 : (1 : ℝ) ≤ 2 * (N * (R + 2)) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * (N * (R + 2)) / ε) := Real.log_nonneg hS1
  have h_step_39531 : Real.log (2 * (N * (R + 2)) / ε) ≤ Λ := by
    apply Real.log_le_log (by linarith)
    calc 2 * (N * (R + 2)) / ε ≤ 2 * (22 * N * (T + 1) / ε) / ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          linarith
      _ = 44 * N * (T + 1) / ε ^ 2 := by
          field_simp
          ring
      _ ≤ 100 * N * (T + 1) / ε ^ 2 := by
          apply div_le_div_of_nonneg_right _ h_step_46152.le
          nlinarith
  have h_step_17208 : 0 ≤ N ^ 2 * (T + 1) / ε * Λ := mul_nonneg (by positivity) (by linarith)
  have h_step_10229 : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
      44000 * (N ^ 2 * (T + 1) / ε * Λ) := by
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
          N * 2000 * (22 * N * (T + 1) / ε) * Λ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h_step_49971 (by positivity)) h_step_39531 h_step_46413 (by positivity)
      _ = 44000 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
  have hK0 : 0 ≤ N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) :=
    mul_nonneg (mul_nonneg (by positivity) h_step_49122.le) h_step_46413
  have h_step_39874 : √T ≤ T + 1 := by nlinarith [sq_nonneg (√T - 1)]
  have h_step_17581 : N * (T + 1) ≤ N ^ 2 * (T + 1) / ε * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have h4 : N * (T + 1) * ε ≤ N * (T + 1) := by nlinarith
    have h_step_12207 : 1 ≤ N * Λ := one_le_mul_of_one_le_of_one_le hN h_step_25591
    have h5 : N * (T + 1) ≤ N ^ 2 * (T + 1) * Λ := by
      calc N * (T + 1) = N * (T + 1) * 1 := by ring
        _ ≤ N * (T + 1) * (N * Λ) := mul_le_mul_of_nonneg_left h_step_12207 (mul_nonneg (by linarith) (by linarith))
        _ = N ^ 2 * (T + 1) * Λ := by ring
    linarith
  have h3 : N * √T ≤ N * (T + 1) := mul_le_mul_of_nonneg_left h_step_39874 h_step_7190.le
  have h_step_8117 : N * (2000 * (√T + 1 + 1)) ≤ 6000 * (N ^ 2 * (T + 1) / ε * Λ) := by nlinarith
  have h_step_33868 : 0 ≤ N * (2000 * (√T + 1 + 1)) := by positivity
  constructor
  · linarith
  · have : 10 ^ 6 * N ^ 2 * (T + 1) / ε * Λ = 10 ^ 6 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
    rw [this]
    linarith

theorem dist_log_le_of_card_lem (w : AuxNs1686) {ℓ : Nat.Primes} (n : w.A.X ℓ) (hn : (w.A.pl ℓ).aux_sym_10069 n = 0) {N : ℕ} {Γ : Type}
    [Fintype Γ] (Y : Fin N → aux_sym_1797 → Γ) (hY : AuxNs2909 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n AuxNs423.o +
      10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h_step_7917, h_step_23585⟩ := aux_iff_lem_1763.mp hY
  have h_step_46249 : ∀ j, Loc (Y j) := fun j => (h_step_7917 j).1
  have h_step_38515 : ∀ j, H (Y j) = Real.log (Fintype.card Γ) := fun j => (h_step_7917 j).H
  have h_step_42719 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have h_step_53037 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_step_3028 : √T ^ 2 = T := Real.sq_sqrt hT
  set T₀ : ℝ := √T + 1 with hT₀
  set R : ℝ := 10 * T₀ ^ 2 / ε with h_step_40938
  set B₀ : ℝ := 2000 * (T₀ + 1) with hB₀
  have h_step_55984 : 1 ≤ T₀ := by linarith
  have hR1 : 1 ≤ R := by
    rw [h_step_40938, le_div_iff₀ hε]
    nlinarith
  have hA : ∀ j ∈ (Finset.univ : Finset (Fin N)), w.aux_sym_49 (aux_sym_9505 w.A.toAuxStruct53 (Y j)) R B₀ ε := by
    intro j _
    refine aux_lem_15272 w (h_step_46249 j) h_step_55984 hε aux_sym_3785 ?_
    rw [h_step_38515 j]
    nlinarith
  have hp0 : ∀ j ∈ (Finset.univ : Finset (Fin N)), (aux_sym_9505 w.A.toAuxStruct53 (Y j)).aux_sym_181 = 0 :=
    fun j _ => (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_46249 j))).1
  obtain ⟨v, h_step_51284, h_step_35170, h_step_12332⟩ := dist_log_le_of_finset_lem_2 w (Finset.univ : Finset (Fin N)) (N := N) (by simp)
    (fun j => aux_sym_9505 w.A.toAuxStruct53 (Y j)) hp0 (fun _ => B₀) (fun _ => ε) hA hε aux_sym_3785 hR1 rfl rfl
  let ν : aux_sym_279.AuxNs3 w.A :=
    { supp := {ℓ}
      n := Function.update (fun aux_sym_3989 => (w.A.pl aux_sym_3989).aux_sym_344 0) ℓ n
      aux_sym_10069 := by
        intro aux_sym_3989
        by_cases h : aux_sym_3989 = ℓ
        · subst h
          simpa using hn
        · rw [Function.update_of_ne h]
          exact ((w.A.pl aux_sym_3989).dist_nnreal_eq_zero_lem 0 0).2.1 }
  have hbs : ∀ y, aux_sym_2836 ν y = Real.log ℓ * (w.A.pl ℓ).b y n := by
    intro y
    simp [aux_sym_2836, ν]
  have aux_sym_1270 : distSumDef ν = Real.log ℓ * dist n AuxNs423.o := by
    simp [distSumDef, ν]
  have h_step_52804 : w.d.aux_sym_7532 ν v = w.d.D v - Real.log ℓ * (w.A.pl ℓ).b v n := by
    simp [AuxNs273.aux_sym_7532, ν]
  have h1 := h_step_12332 ν
  rw [h_step_52804, aux_sym_1270] at h1
  simp only [hbs] at h1
  have hD := w.d.aux_sym_3481 h_step_51284.fin
  have aux_sym_903 : aux_sym_4518 (Finset.univ : Finset (Fin N)) (fun j => aux_sym_9505 w.A.toAuxStruct53 (Y j)) =
      aux_sym_9505 w.A.toAuxStruct53 (fun ω j => Y j ω) := by
    rw [← aux_eq_lem_4154 w.A.toAuxStruct53 h_step_23585 h_step_46249]
    unfold aux_sym_4646
    simp
  have hnb : aux_sym_2804 (aux_sym_4518 (Finset.univ : Finset (Fin N)) (fun j => aux_sym_9505 w.A.toAuxStruct53 (Y j))) ≤ √(N * T) := by
    rw [aux_sym_903]
    have h2 := aux_eq_lem_12804 (W := w.A.toAuxStruct53) hY.1
    rw [h_step_42719] at h2
    rw [← Real.sqrt_sq (aux_sym_6881 _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have aux_sym_6491 : (∑ i ∈ (Finset.univ : Finset (Fin N)), (fun _ => ε) i) + 4 * N * ε = 5 * N * ε := by
    simp
    ring
  rw [aux_sym_6491] at h1 h_step_35170
  have hdn : 0 ≤ dist n AuxNs423.o := dist_nonneg
  have hbv : (w.A.pl ℓ).b v n ≤ (√(N * T) + 5 * N * ε) * dist n AuxNs423.o := by
    have hv1 : aux_sym_2804 v ≤ dist v (aux_sym_4518 (Finset.univ : Finset (Fin N)) (fun j => aux_sym_9505 w.A.toAuxStruct53 (Y j))) +
        aux_sym_2804 (aux_sym_4518 (Finset.univ : Finset (Fin N)) (fun j => aux_sym_9505 w.A.toAuxStruct53 (Y j))) := by
      simp only [aux_sym_10020.aux_sym_2804]
      exact dist_triangle _ _ _
    calc (w.A.pl ℓ).b v n ≤ |(w.A.pl ℓ).b v n| := le_abs_self _
      _ ≤ aux_sym_2804 v.aux_sym_2728 * dist n AuxNs423.o := (w.A.pl ℓ).dist_le_lem_175 v n
      _ ≤ aux_sym_2804 v * dist n AuxNs423.o := mul_le_mul_of_nonneg_right (aux_sym_6440.aux_le_lem_2853 (aux_eq_lem_4943 w.A) v) hdn
      _ ≤ (√(N * T) + 5 * N * ε) * dist n AuxNs423.o := by
        apply mul_le_mul_of_nonneg_right _ hdn
        linarith
  have hθs : N * θ ≤ ∑ j : Fin N, (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have h_step_44469 : (2 : ℝ) ≤ (ℓ : ℕ) := by exact_mod_cast ℓ.2.two_le
  have hL2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) h_step_44469
  have h_step_11388 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_step_25146 : 0 < Real.log ℓ := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  set K : ℝ := N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) with hK
  set aux_sym_5898 : ℝ := ∑ j : Fin N, (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (Y j)) n with h_step_43592
  have hNB : (N : ℝ) * B₀ = 2000 * (N * (T₀ + 1)) := by
    rw [hB₀]
    ring
  have hS' : ∑ j : Fin N, Real.log ℓ * (w.A.pl ℓ).b (aux_sym_9505 w.A.toAuxStruct53 (Y j)) n = Real.log ℓ * aux_sym_5898 := by
    rw [h_step_43592, Finset.mul_sum]
  have h_step_47151 := mul_le_mul_of_nonneg_left hbv h_step_25146.le
  have h_step_23886 := mul_le_mul_of_nonneg_left hθs h_step_25146.le
  have key : Real.log ℓ * (N * θ) ≤ (N * B₀ + K) +
      Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n AuxNs423.o) := by
    calc Real.log ℓ * (N * θ) ≤ Real.log ℓ * aux_sym_5898 := h_step_23886
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n AuxNs423.o) + Real.log ℓ * (w.A.pl ℓ).b v n := by
        linarith
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n AuxNs423.o) +
          Real.log ℓ * ((√(N * T) + 5 * N * ε) * dist n AuxNs423.o) := by
        linarith
      _ = (N * B₀ + K) + Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n AuxNs423.o) := by
        ring
  have hX : N * θ - (√(N * T) + 10 * N * ε) * dist n AuxNs423.o ≤ (N * B₀ + K) / Real.log ℓ := by
    rw [le_div_iff₀ h_step_25146]
    nlinarith
  have hc := log_le_lem_504 hN1 hT hε aux_sym_3785
  have h0 : 0 ≤ N * B₀ + K := by
    rw [hK, hB₀, h_step_40938, hT₀]
    exact hc.1
  have hPi : 2 * (N * B₀ + K) ≤ 10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
    rw [hK, hB₀, h_step_40938, hT₀]
    exact hc.2
  have aux_sym_2075 : (N * B₀ + K) / Real.log ℓ ≤ 2 * (N * B₀ + K) := by
    rw [div_le_iff₀ h_step_25146]
    calc N * B₀ + K = (N * B₀ + K) * 1 := by ring
      _ ≤ (N * B₀ + K) * (2 * Real.log ℓ) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = 2 * (N * B₀ + K) * Real.log ℓ := by ring
  linarith

end aux_sym_9833
