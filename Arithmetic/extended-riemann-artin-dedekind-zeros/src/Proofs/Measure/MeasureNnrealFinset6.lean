module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Metric.DistNnrealFinset16
import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace aux_sym_7504

theorem aux_lem_28815 {Γ Δ : Type} {Y : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 Y Z) {y : w.A.M.F} (hy : aux_sym_34 Y y) :
    aux_sym_34 Z y := by
  intro r hr
  apply hy r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem aux_sym_10174 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : w.A.M.F) := fun r _ => aux_sym_9332 r

theorem aux_le_lem_3726 (u v : w.A.M.F) : aux_sym_2804 (u ⊞₂ v) ≤ aux_sym_2804 u + aux_sym_2804 v := by
  have h := dist_lem_19 u v 0 0
  rw [aux_sym_4274] at h
  exact h

theorem small (T e : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) :
    100 * e * T ≤ 1 ∧ 100 * e * T + 3 * √T / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  set u := T ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_51393 : u ^ 6 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_10942 : 1000 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 6 < 1000 ^ 6 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h_step_36220 : (1000 : ℝ) ^ 6 ≤ 10 ^ 5000 :=
      calc (1000 : ℝ) ^ 6 = 10 ^ 18 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have aux_sym_10106 : (10 : ℝ) ^ 5000 ≤ u ^ 6 := h_step_51393 ▸ hT
    exact absurd (h1.trans_le (h_step_36220.trans aux_sym_10106)) (lt_irrefl _)
  have hsq : √T = u ^ 3 := by
    rw [← h_step_51393, show u ^ 6 = (u ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h_step_1806 : T ^ (-((1 / 3 : ℝ) ^ 1)) = (u ^ 2)⁻¹ := by
    rw [show ((1 / 3 : ℝ)) ^ 1 = 1 / 3 by norm_num, Real.rpow_neg aux_sym_4786.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have aux_sym_7719 : T ^ (-20 : ℝ) = (u ^ 120)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  rw [aux_sym_7719] at he
  rw [h_step_1806, hsq, ← h_step_51393]
  have hu1 : (1 : ℝ) ≤ u := le_trans (by norm_num) h_step_10942
  have h_step_42554 : u ^ 10 ≤ u ^ 120 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_step_256 : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 120 := by
    have : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 6 * (u * u ^ 3) := by gcongr
    nlinarith [show u ^ 6 * (u * u ^ 3) = u ^ 10 by ring]
  have hA : e * u ^ 6 ≤ (1000 * u ^ 3)⁻¹ := by
    calc e * u ^ 6 ≤ (u ^ 120)⁻¹ * u ^ 6 := by gcongr
      _ ≤ (1000 * u ^ 3)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
  have hB : 3 * u ^ 3 / u ^ 6 = 3 * (u ^ 3)⁻¹ := by
    field_simp
  have hC : (u ^ 3)⁻¹ ≤ (u ^ 2)⁻¹ / 1000 := by
    rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hu0 2]
  have hD : (1000 * u ^ 3)⁻¹ = (u ^ 3)⁻¹ / 1000 := by
    field_simp
  rw [hD] at hA
  have h2 : 0 ≤ (u ^ 2)⁻¹ := by positivity
  constructor
  · have : (u ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    nlinarith
  · rw [hB]
    nlinarith

theorem aux_lem_13630 {T : ℝ} (h_step_49552 : (100 : ℝ) ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T / 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_step_49552
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs := Real.sq_sqrt aux_sym_4786.le
  have hs0 := Real.sqrt_nonneg T
  have h2 : 2 ≤ √T := by
    by_contra aux_sym_514
    push_neg at aux_sym_514
    have h4 := mul_lt_mul'' aux_sym_514 aux_sym_514 hs0 hs0
    have h5 : √T ^ 2 < 4 := by rw [sq]; linarith
    rw [hs] at h5
    linarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2)]

theorem finset_sum_eq_lem_75 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k} (hX : AuxNs2970 h_step_54834)
    {x x' : κ → w.A.M.F} (hx : ∀ k, x k ∈ auxDef_11741 w.A (h_step_54834 k)) (hx' : ∀ k, x' k ∈ auxDef_11741 w.A (h_step_54834 k)) :
    aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') = ∑ k, aux_sym_6129 (x k) (x' k) := by
  obtain ⟨-, -, hip, -⟩ := dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) (Z' := fun _ : aux_sym_1797 => ()) hX
    (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 hX.1)) (fun k => aux_lem_16178 w.A (h_step_54834 k))
    (fun k y hy => ⟨aux_lem_17726 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (aux_sym_10174 (w := w) _) (aux_sym_10174 (w := w) _)
  simpa using hip

theorem aux_le_lem_1939 (N : ℕ) : √(N : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    have hs := Real.sq_sqrt (le_trans zero_le_one h1)
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith

end aux_sym_7504

end aux_sym_10207.aux_sym_7357

