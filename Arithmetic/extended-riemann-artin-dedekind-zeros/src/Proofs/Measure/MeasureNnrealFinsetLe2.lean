module

public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Measure.MeasurePolyMatrixEq14
public import Proofs.Measure.MeasurePolyMatrixEq20
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 aux_sym_10020

theorem aux_le_lem_3408 {A : aux_sym_279} {k : ℕ} (F : aux_sym_4778.AuxNs5834 A k) {ϱ : ℝ} (h_step_2350 : ∀ v, aux_sym_2804 (F.E.z v) ≤ ϱ) :
    F.aux_sym_10325 ≤ (k * ϱ - aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 ((1 : ℚ), 0))) * aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 ((1 : ℚ), 0)) +
      (k * ϱ - aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 ((1 : ℚ), 0))) ^ 2 / (2 * k) := by
  have aux_sym_969 : (2 : ℝ) ≤ k := by exact_mod_cast F.two_le
  have h_step_17142 : (0 : ℝ) < k := by linarith
  have h_step_23817 : ∀ s : ℚ, aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 (s, 1)) = aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 ((1 : ℚ), 0)) := fun s => by
    rw [F.E.aux_sym_228.aux_eq_lem_11738 (p := (s, 1)) (by simp), F.E.aux_sym_228.aux_eq_lem_11738 (p := ((1 : ℚ), 0)) (by simp)]
  have h_step_26860 : F.E.aux_sym_228.auxDef_7978 F.E.aux_sym_228 = aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 ((1 : ℚ), 0)) ^ 2 :=
    F.E.aux_sym_228.aux_eq_lem_7502 (p := ((1 : ℚ), 0)) (by simp)
  set η' := aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 ((1 : ℚ), 0)) with aux_sym_600
  have h_step_25833 : 0 ≤ η' := aux_sym_6881 _
  have h_step_18726 : ∀ v, 0 ≤ aux_sym_2804 (F.E.z v) := fun v => aux_sym_6881 _
  have hip : ∀ v, aux_sym_6129 (F.E.z v) (F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)) ≤ ϱ * η' := fun v => by
    refine (le_abs_self _).trans ((aux_le_lem_2748 _ _).trans ?_)
    rw [h_step_23817]
    exact mul_le_mul_of_nonneg_right (h_step_2350 v) h_step_25833
  have hsq : ∀ v, aux_sym_2804 (F.E.z v) ^ 2 ≤ ϱ ^ 2 := fun v => pow_le_pow_left₀ (h_step_18726 v) (h_step_2350 v) 2
  have hs1 : ∑ v, aux_sym_6129 (F.E.z v) (F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)) ≤ k * (ϱ * η') := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp
  have aux_sym_4074 : ∑ v, aux_sym_2804 (F.E.z v) ^ 2 ≤ k * ϱ ^ 2 := by
    refine (Finset.sum_le_sum fun v _ => hsq v).trans ?_
    simp
  have hc : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one h_step_17142]
    linarith
  have t1 := mul_le_mul_of_nonneg_left hs1 hc
  have t2 : 1 / 2 * ∑ v, aux_sym_2804 (F.E.z v) ^ 2 ≤ 1 / 2 * (k * ϱ ^ 2) := by linarith
  have aux_sym_8526 : (1 - 1 / (k : ℝ)) * (k * (ϱ * η')) - (1 - 1 / (2 * k : ℝ)) * η' ^ 2 + 1 / 2 * (k * ϱ ^ 2) =
      (k * ϱ - η') * η' + (k * ϱ - η') ^ 2 / (2 * k) := by
    field_simp
    ring
  simp only [aux_sym_4778.AuxNs5834.aux_sym_10325]
  rw [h_step_26860]
  linarith

theorem aux_le_lem_6481 {k lam P P' E₁ E₂ K η' : ℝ} (hk : 1 ≤ k) (aux_sym_6910 : 0 ≤ lam) (hP' : 3 / 4 * P ≤ P') (h_step_40482 : P' ≤ P)
    (h_step_20940 : 0 ≤ E₁) (h_step_26162 : 0 ≤ E₂) (h_step_25833 : 0 ≤ η') (h_step_39752 : η' ≤ K) (hK : K ≤ lam * P + E₁) (hη : lam * P' - E₂ ≤ η') :
    (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤
      lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) + 4 * (E₁ + E₂) * (lam * P + E₁ + E₂) := by
  have hP0 : 0 ≤ P := by linarith
  have h_step_52263 : 0 ≤ P' := by linarith
  have h_step_26212 : 0 ≤ lam * P := mul_nonneg aux_sym_6910 hP0
  have aux_sym_6142 : 0 < 2 * k := by linarith
  have h_step_2061 : (2 * k) ≠ 0 := aux_sym_6142.ne'
  set E := E₁ + E₂ with hE
  have h_step_4308 : 0 ≤ E := by linarith
  have h_step_35130 : 0 ≤ lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) :=
    mul_nonneg (sq_nonneg lam) (add_nonneg (mul_nonneg (by linarith) h_step_52263) (div_nonneg (sq_nonneg _) aux_sym_6142.le))
  have h_step_11403 : 0 ≤ E * (lam * P + E₁ + E₂) := mul_nonneg h_step_4308 (by linarith)
  by_cases h_step_6520 : lam * P + E₁ ≤ 2 * (lam * P' - E₂)
  · set m := lam * P' - E₂ with hm
    have hm0 : 0 ≤ m := by linarith
    have h_step_38958 : K ≤ 2 * m := hK.trans h_step_6520
    have h1 : (η' - m) * (K - η' - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (η' - m) * (2 * K - η' - m) / (2 * k) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) aux_sym_6142.le
    have key : (K - η') * η' + (K - η') ^ 2 / (2 * k) - ((K - m) * m + (K - m) ^ 2 / (2 * k)) =
        (η' - m) * (K - η' - m) - (η' - m) * (2 * K - η' - m) / (2 * k) := by
      field_simp
      ring
    have s1 : (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤ (K - m) * m + (K - m) ^ 2 / (2 * k) := by linarith
    set D₀ := lam * (P - P') + E with h_step_19176
    have aux_sym_6653 : 0 ≤ K - m := by linarith
    have h_step_45764 : K - m ≤ D₀ := by linarith
    have s2 : (K - m) * m ≤ D₀ * m := mul_le_mul_of_nonneg_right h_step_45764 hm0
    have aux_sym_7098 : (K - m) ^ 2 / (2 * k) ≤ D₀ ^ 2 / (2 * k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ aux_sym_6653 h_step_45764 2) aux_sym_6142.le
    have hD0 : 0 ≤ D₀ := aux_sym_6653.trans h_step_45764
    have aux_sym_9858 : D₀ * m ≤ D₀ * (lam * P') := mul_le_mul_of_nonneg_left (by linarith) hD0
    have hx : 0 ≤ 2 * (lam * (P - P')) * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg aux_sym_6910 (by linarith))) h_step_4308) (sq_nonneg E)
    have aux_sym_4813 : D₀ ^ 2 / (2 * k) =
        (lam * (P - P')) ^ 2 / (2 * k) + (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) := by
      rw [h_step_19176]; ring
    have aux_sym_2697 : (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) ≤ (2 * (lam * (P - P')) * E + E ^ 2) / 2 :=
      div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    have aux_sym_6329 : (lam * (P - P')) ^ 2 / (2 * k) = lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    have h_step_12797 : D₀ * (lam * P') = lam ^ 2 * ((P - P') * P') + E * (lam * P') := by rw [h_step_19176]; ring
    have h_step_21469 : E * (lam * P') + (2 * (lam * (P - P')) * E + E ^ 2) / 2 ≤ E * (lam * P + E₁ + E₂) := by
      have : E ^ 2 = E * E := sq E
      nlinarith
    have h_step_28009 : lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) =
        lam ^ 2 * ((P - P') * P') + lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    linarith
  · push_neg at h_step_6520
    have h_step_42572 : lam * (3 / 4 * P) ≤ lam * P' := mul_le_mul_of_nonneg_left hP' aux_sym_6910
    have aux_sym_2065 : K ≤ 4 * E := by linarith
    have hK0 : 0 ≤ K := h_step_25833.trans h_step_39752
    have t1 : (K - η') ^ 2 / (2 * k) ≤ (K - η') ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have t2 : (K - η') * η' + (K - η') ^ 2 / 2 ≤ K ^ 2 / 2 := by nlinarith
    have aux_sym_9222 : K ^ 2 ≤ 4 * E * (lam * P + E₁ + E₂) := by nlinarith
    nlinarith

end aux_sym_10207.aux_sym_5838.AuxNs5434
