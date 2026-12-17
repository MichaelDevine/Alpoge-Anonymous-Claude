module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Metric.ZmodDistExpLe8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_of_nnreal_lem_2 (w : AuxNs1686 L) (sc : AuxStruct286) (β : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc β (q α) (a α))
    (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : AuxNs2909 fun ω α => X α ω) :
    aux_sym_2804 (w.nnrealFinsetDef J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have hz : ∀ l : List σ, (l.map fun _ => (0 : w.W.M.F)).foldr (· ⊞₂ ·) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldr_cons, ih]; exact aux_sym_3680 _
  have h0 : aux_sym_4518 Finset.univ (fun _ : σ => (0 : w.W.M.F)) = 0 := by
    unfold aux_sym_4518
    exact hz _
  have hU : ∀ α, AuxNs2909 (X α) := fun α => ((aux_iff_lem_1763.mp hX).1 α)
  have hlip := dist_sum_le_of_finset_lem_2 Finset.univ (fun α => (J α).Y (X α)) (fun _ => (0 : w.W.M.F))
  rw [h0] at hlip
  have hle : ∀ α ∈ Finset.univ, dist ((J α).Y (X α)) 0 ≤ 2 * √sc.T := fun α _ =>
    AuxNs1686.AuxNs3805.aux_sym_9458 w (J α) (hU α)
  calc aux_sym_2804 (w.nnrealFinsetDef J X) = dist (aux_sym_4518 Finset.univ fun α => (J α).Y (X α)) 0 := rfl
    _ ≤ ∑ α, dist ((J α).Y (X α)) 0 := hlip
    _ ≤ ∑ _α : σ, 2 * √sc.T := Finset.sum_le_sum hle
    _ = 2 * √sc.T * Fintype.card σ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem aux_le_lem_5640 {T N k z ε β ζ aux_sym_3442 δ aux_sym_9065 : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ≤ T)
    (aux_sym_6640 : 1 ≤ k) (hk : k ≤ T) (h_step_18726 : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N)
    (hβ : N ≤ β) (aux_sym_4691 : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ aux_sym_3442) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * ((aux_sym_9065 + 1) * (ε * √k) + δ) * (10 * min aux_sym_3442 (β * T) * √(k * z)) +
        (√N * (ζ + ((aux_sym_9065 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * min aux_sym_3442 (β * T) * √(k * z)) ≤
      N * k * (β / T + 400 * aux_sym_9065 * ε * aux_sym_3442 * √z) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_6142 : 0 ≤ k := by linarith
  have h_step_5649 : 1 ≤ T ^ 9 := one_le_pow₀ aux_sym_9572
  have hN1 : 1 ≤ N := le_trans h_step_5649 hN
  have aux_sym_6804 : 0 < N := by linarith
  have h_step_45916 : 0 < β := by linarith
  have h_step_45884 : 0 ≤ β * T := by positivity
  set m := min aux_sym_3442 (β * T) with hm
  have hm0 : 0 ≤ m := le_min hs0 h_step_45884
  have hm1 : m ≤ aux_sym_3442 := min_le_left _ _
  have aux_sym_3668 : m ≤ β * T := min_le_right _ _
  have h_step_37647 : √(k * z) = √k * √z := Real.sqrt_mul aux_sym_6142 z
  have h_step_51512 : √k * √k = k := Real.mul_self_sqrt aux_sym_6142
  have h_step_3562 : √(k * z) ≤ T := by
    rw [show T = √(T ^ 2) from (Real.sqrt_sq aux_sym_4786.le).symm]
    apply Real.sqrt_le_sqrt
    calc k * z ≤ T * T := mul_le_mul hk hz h_step_18726 aux_sym_4786.le
      _ = T ^ 2 := by ring
  have h_step_19959 : √N * √N = N := Real.mul_self_sqrt aux_sym_6804.le
  have h_step_45125 : 0 ≤ √N := Real.sqrt_nonneg N
  have h_step_29068 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  have h_step_48010 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := h_step_19959
  have h_step_13103 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_step_45645 : 0 ≤ √z := Real.sqrt_nonneg z
  have h_step_53975 : 0 ≤ √k := Real.sqrt_nonneg k
  have h_step_31789 : 0 ≤ √(k * z) := Real.sqrt_nonneg _
  have aux_sym_6035 : 0 ≤ δ := by rw [hδ]; positivity
  have h_step_42554 : 10 * m * √(k * z) ≤ 10 * (β * T) * T := by
    calc 10 * m * √(k * z) = 10 * (m * √(k * z)) := by ring
      _ ≤ 10 * ((β * T) * T) := by gcongr
      _ = 10 * (β * T) * T := by ring
  have h_step_42131 : 0 ≤ 10 * m * √(k * z) := by positivity
  have h_step_23329 : 10000 ≤ T ^ 2 := by nlinarith
  have h_step_34892 : 80 * √T * T ^ 3 ≤ √N := by
    rw [Real.le_sqrt (by positivity) aux_sym_6804.le]
    have hsq : (√T) ^ 2 = T := Real.sq_sqrt aux_sym_4786.le
    have h7 : (80 * √T * T ^ 3) ^ 2 = 6400 * T ^ 7 := by
      calc (80 * √T * T ^ 3) ^ 2 = 6400 * (√T) ^ 2 * T ^ 6 := by ring
        _ = 6400 * T ^ 7 := by rw [hsq]; ring
    rw [h7]
    have aux_sym_10106 : 6400 * T ^ 7 ≤ T ^ 9 := by
      calc 6400 * T ^ 7 ≤ T ^ 2 * T ^ 7 := by gcongr; linarith
        _ = T ^ 9 := by ring
    linarith
  have hA : N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * aux_sym_3442 * √z := by
    rw [h_step_37647]
    have e : N * (ε * √k) * (10 * m * (√k * √z)) = 10 * N * (√k * √k) * ε * m * √z := by ring
    rw [e, h_step_51512]
    gcongr
  have hB : √N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * aux_sym_3442 * √z := by
    rw [h_step_37647]
    have e : √N * (ε * √k) * (10 * m * (√k * √z)) = 10 * √N * (√k * √k) * ε * m * √z := by ring
    rw [e, h_step_51512]
    gcongr
  have hC : √N * ζ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    have h1 : √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by
      calc √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * m * √(k * z)) := by gcongr
        _ ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by gcongr
    have h2 : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) ≤ N * k * β := by
      have e : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) = (80 * √T * T ^ 3) * √N * (k * β) := by ring
      rw [e]
      have aux_sym_8713 : 0 ≤ k * β := by positivity
      calc (80 * √T * T ^ 3) * √N * (k * β) ≤ √N * √N * (k * β) := by gcongr
        _ = N * k * β := by rw [h_step_19959]; ring
    rw [le_div_iff₀ (by positivity)]
    calc √N * ζ * (10 * m * √(k * z)) * (4 * T)
        ≤ √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ N * k * β := h2
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h_step_353 : (N * δ + √N * δ + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) ≤
      34 * N ^ 2 * δ * (10 * m * √(k * z)) := by
    have h1 : N * δ + √N * δ + 32 * N ^ 2 * δ ≤ 34 * N ^ 2 * δ := by
      have a1 : N * δ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_right hNN aux_sym_6035
      have a2 : √N * δ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_right (h_step_48010.trans hNN) aux_sym_6035
      linarith
    exact mul_le_mul_of_nonneg_right h1 h_step_42131
  have hD : 34 * N ^ 2 * δ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    rw [hδ]
    have aux_sym_8951 : 0 < T ^ 5 := by positivity
    have e1 : 34 * N ^ 2 * (1 / (N * T ^ 5)) = 34 * N / T ^ 5 := by field_simp
    rw [e1]
    have h3 : 34 * N / T ^ 5 * (10 * m * √(k * z)) ≤ 34 * N / T ^ 5 * (10 * (β * T) * T) :=
      mul_le_mul_of_nonneg_left h_step_42554 (by positivity)
    have h4 : 34 * N / T ^ 5 * (10 * (β * T) * T) ≤ N * k * β / (4 * T) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ aux_sym_8951 (by positivity)]
      have h_step_33949 : T ^ 2 ≤ k * T ^ 2 := le_mul_of_one_le_left (by positivity) aux_sym_6640
      have aux_sym_10464 : 1360 ≤ k * T ^ 2 := by linarith
      have h_step_16038 : 0 ≤ N * β * T ^ 3 := by positivity
      calc 34 * N * (10 * (β * T) * T) * (4 * T) = 1360 * (N * β * T ^ 3) := by ring
        _ ≤ (k * T ^ 2) * (N * β * T ^ 3) := mul_le_mul_of_nonneg_right aux_sym_10464 h_step_16038
        _ = N * k * β * T ^ 5 := by ring
    linarith
  have hsplit : N * k * β / (2 * T) + N * ((aux_sym_9065 + 1) * (ε * √k) + δ) * (10 * m * √(k * z)) +
        (√N * (ζ + ((aux_sym_9065 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) =
      N * k * β / (2 * T) + (aux_sym_9065 + 1) * (N * (ε * √k) * (10 * m * √(k * z))) +
        (aux_sym_9065 + 1) * (√N * (ε * √k) * (10 * m * √(k * z))) + √N * ζ * (10 * m * √(k * z)) +
        (N * δ + √N * δ + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) := by ring
  rw [hsplit]
  have hc0 : 0 ≤ aux_sym_9065 + 1 := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA hc0
  have hB' := mul_le_mul_of_nonneg_left hB hc0
  have h_step_54353 : 0 ≤ 10 * N * k * ε * aux_sym_3442 * √z := by positivity
  have h_step_31711 : 2 * ((aux_sym_9065 + 1) * (10 * N * k * ε * aux_sym_3442 * √z)) ≤ 40 * aux_sym_9065 * (10 * N * k * ε * aux_sym_3442 * √z) := by
    have h2 : 2 * (aux_sym_9065 + 1) ≤ 40 * aux_sym_9065 := by linarith
    calc 2 * ((aux_sym_9065 + 1) * (10 * N * k * ε * aux_sym_3442 * √z)) = (2 * (aux_sym_9065 + 1)) * (10 * N * k * ε * aux_sym_3442 * √z) := by
          ring
      _ ≤ 40 * aux_sym_9065 * (10 * N * k * ε * aux_sym_3442 * √z) := mul_le_mul_of_nonneg_right h2 h_step_54353
  have hfin : N * k * β / (2 * T) + N * k * β / (4 * T) + N * k * β / (4 * T) = N * k * β / T := by
    field_simp; ring
  have hrhs : N * k * (β / T + 400 * aux_sym_9065 * ε * aux_sym_3442 * √z) =
      N * k * β / T + 40 * aux_sym_9065 * (10 * N * k * ε * aux_sym_3442 * √z) := by ring
  rw [hrhs]
  linarith

theorem log_le_of_exp_lem_6 {N R T β G k ε δ aux_sym_9065 : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T) (hc1 : 1 ≤ aux_sym_9065)
    (h_step_14040 : aux_sym_9065 ≤ T) (h_step_26254 : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (aux_sym_9065 * R + 2)) ≤ (N * R * T) ^ 12 ∧
      2 * N * aux_sym_9065 * (N * (aux_sym_9065 * R + 2)) * Real.log (2 * (N * (aux_sym_9065 * R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      2 * N * aux_sym_9065 * (N * (aux_sym_9065 * R + 2)) * Real.log (2 * (N * (aux_sym_9065 * R + 2)) / δ) ≤
        (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * ((aux_sym_9065 + 1) * (ε * √k) + δ) + 5 * N * δ ≤ 4 * aux_sym_9065 * (ε + 1 / T) * √(k * N) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_6804 : 0 < N := by linarith
  have h_step_12408 : 0 < R := by linarith
  have hc0 : 0 < aux_sym_9065 := by linarith
  have hx1 : 100 ≤ N * R * T := by
    have : 1 * 1 * 100 ≤ N * R * T := by gcongr
    linarith
  have hx0 : 0 < N * R * T := by linarith
  have hS0 : 0 < N * (aux_sym_9065 * R + 2) := by positivity
  have hS : N * (aux_sym_9065 * R + 2) ≤ 3 * (N * R * T) := by
    have h1 : aux_sym_9065 * R ≤ T * R := mul_le_mul_of_nonneg_right h_step_14040 h_step_12408.le
    have h2 : 2 ≤ 2 * (R * T) := by nlinarith
    nlinarith
  have aux_sym_6035 : 0 < δ := by rw [hδ]; positivity
  have h_step_23697 : N * R * T ≤ (N * R * T) ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
  have hrange : 2 * (N * (aux_sym_9065 * R + 2)) ≤ (N * R * T) ^ 12 := by
    have e : (N * R * T) ^ 12 = (N * R * T) ^ 11 * (N * R * T) := by ring
    rw [e]
    have : 6 ≤ (N * R * T) ^ 11 := by linarith
    nlinarith
  have h_step_28292 : 2 * (N * (aux_sym_9065 * R + 2)) / δ = 2 * (N * (aux_sym_9065 * R + 2)) * (N * T ^ 5) := by
    rw [hδ]; field_simp
  have aux_sym_5417 : Real.log (2 * (N * (aux_sym_9065 * R + 2)) / δ) ≤ 2 * (N * (aux_sym_9065 * R + 2)) * (N * T ^ 5) := by
    rw [h_step_28292]
    have hpos : 0 < 2 * (N * (aux_sym_9065 * R + 2)) * (N * T ^ 5) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h_step_4059 : 2 * N * aux_sym_9065 * (N * (aux_sym_9065 * R + 2)) * Real.log (2 * (N * (aux_sym_9065 * R + 2)) / δ) ≤
      36 * (N ^ 4 * R ^ 2 * T ^ 8) := by
    have hc : 0 ≤ 2 * N * aux_sym_9065 * (N * (aux_sym_9065 * R + 2)) := by positivity
    calc 2 * N * aux_sym_9065 * (N * (aux_sym_9065 * R + 2)) * Real.log (2 * (N * (aux_sym_9065 * R + 2)) / δ)
        ≤ 2 * N * aux_sym_9065 * (N * (aux_sym_9065 * R + 2)) * (2 * (N * (aux_sym_9065 * R + 2)) * (N * T ^ 5)) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 hc
      _ = 4 * N ^ 2 * T ^ 5 * aux_sym_9065 * (N * (aux_sym_9065 * R + 2)) ^ 2 := by ring
      _ ≤ 4 * N ^ 2 * T ^ 5 * T * (3 * (N * R * T)) ^ 2 := by gcongr
      _ = 36 * (N ^ 4 * R ^ 2 * T ^ 8) := by ring
  have h_step_34892 : 36 * (N ^ 4 * R ^ 2 * T ^ 8) ≤ (N * R * T) ^ 12 := by
    have aux_sym_9796 : N ^ 4 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
    have h_step_2433 : R ^ 2 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
    have aux_sym_2708 : 36 ≤ T ^ 4 := by
      have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
      norm_num at this ⊢; linarith
    have h_step_42370 : N ^ 4 * R ^ 2 * T ^ 8 ≤ N ^ 12 * R ^ 12 * T ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul aux_sym_9796 h_step_2433 (by positivity) (by positivity)) (by positivity)
    calc 36 * (N ^ 4 * R ^ 2 * T ^ 8) ≤ T ^ 4 * (N ^ 4 * R ^ 2 * T ^ 8) :=
          mul_le_mul_of_nonneg_right aux_sym_2708 (by positivity)
      _ ≤ T ^ 4 * (N ^ 12 * R ^ 12 * T ^ 8) := mul_le_mul_of_nonneg_left h_step_42370 (by positivity)
      _ = (N * R * T) ^ 12 := by ring
  have hL : 1 ≤ Real.log (β * G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_step_26254)]
    exact h_step_26254
  have hxL : (N * R * T) ^ 12 ≤ (N * R * T * Real.log (β * G)) ^ 12 :=
    pow_le_pow_left₀ hx0.le (le_mul_of_one_le_right hx0.le hL) 12
  refine ⟨hrange, le_trans h_step_4059 h_step_34892, le_trans h_step_4059 (le_trans h_step_34892 hxL), ?_⟩
  have aux_sym_6142 : 0 ≤ k := by linarith
  have hsq : √N * √k = √(k * N) := by rw [mul_comm, ← Real.sqrt_mul aux_sym_6142]
  have h_step_11347 : 1 ≤ √(k * N) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h_step_19959 : √N * √N = N := Real.mul_self_sqrt aux_sym_6804.le
  have h_step_29068 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN
  have h_step_48010 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := h_step_19959
  have aux_sym_10106 : √N * δ + 5 * N * δ ≤ 6 * N * δ := by
    have := mul_le_mul_of_nonneg_right h_step_48010 aux_sym_6035.le
    linarith
  have h_step_25839 : 6 * N * δ = 6 / T ^ 5 := by rw [hδ]; field_simp
  have aux_sym_8951 : 6 / T ^ 5 ≤ 4 / T := by
    rw [div_le_div_iff₀ (by positivity) aux_sym_4786]
    have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
    nlinarith
  have h_step_8061 : 4 / T ≤ 4 * aux_sym_9065 * (1 / T) * √(k * N) := by
    calc 4 / T = 4 * 1 * (1 / T) * 1 := by ring
      _ ≤ 4 * aux_sym_9065 * (1 / T) * √(k * N) := by gcongr
  have h_step_20808 : 0 ≤ ε * √(k * N) := by positivity
  have h_step_53579 : (aux_sym_9065 + 1) * (ε * √(k * N)) ≤ 4 * aux_sym_9065 * (ε * √(k * N)) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_20808
  calc √N * ((aux_sym_9065 + 1) * (ε * √k) + δ) + 5 * N * δ
        = (aux_sym_9065 + 1) * (ε * (√N * √k)) + (√N * δ + 5 * N * δ) := by ring
    _ ≤ (aux_sym_9065 + 1) * (ε * √(k * N)) + 6 / T ^ 5 := by rw [hsq]; linarith
    _ ≤ 4 * aux_sym_9065 * (ε * √(k * N)) + 4 * aux_sym_9065 * (1 / T) * √(k * N) := by linarith
    _ = 4 * aux_sym_9065 * (ε + 1 / T) * √(k * N) := by ring

end aux_sym_9833.Field.AuxNs305
