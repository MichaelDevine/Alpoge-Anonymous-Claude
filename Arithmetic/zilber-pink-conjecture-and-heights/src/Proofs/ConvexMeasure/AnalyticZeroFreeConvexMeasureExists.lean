module

public import Proofs.ConvexMeasure.AnalyticZeroFreeMatrixLinearLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure288
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart9

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter

theorem ConvexMeasureNs1848.convex_measure_exists_lem_522 {𝒬 : Set ℕ} (h : ConvexMeasureNs1848 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, ∃ q ∈ 𝒬, x ^ A ≤ q ∧ (q : ℝ) ≤ x ^ B := by
  classical
  obtain ⟨B, c, hc, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, eventually_ge_atTop 0] with x hx hx0
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  rw [Finset.sum_eq_zero fun q hq => ?_] at hx
  · linarith
  obtain ⟨hq, h_step_hyp_28438⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hq
  exact ((coeff_ne_zero_of_val_lem q h_step_hyp_28438 (Nat.ceil_le.1 h1)).not_ge
    ((Nat.le_floor_iff (rpow_nonneg hx0 B)).1 h2)).elim

theorem log_le_lem_744 {x δ : ℝ} (hx : 1 ≤ x) (hδ : δ ≤ 1 / 2) :
    (25 / 12 + Real.log x) / x ≤ 49 / 12 * x ^ (-δ) := by
  have hx0 : 0 < x := by linarith
  have diff_on_diff_exists_lem_8 : Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hx0.le (by norm_num)
  have matrix_linear_le_lem_796 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hnum : 25 / 12 + Real.log x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) := by
    rw [div_div_eq_mul_div, div_one] at diff_on_diff_exists_lem_8
    linarith
  have hsub : x ^ (1 / 2 : ℝ) / x = x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_sub_one hx0.ne']
    norm_num
  have hmono : x ^ (-(1 / 2) : ℝ) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc (25 / 12 + Real.log x) / x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) / x :=
        div_le_div_of_nonneg_right hnum hx0.le
    _ = 49 / 12 * (x ^ (1 / 2 : ℝ) / x) := by ring
    _ ≤ 49 / 12 * x ^ (-δ) := by rw [hsub]; gcongr

theorem log_le_lem_802 {x x' p : ℝ} (hp : 1 ≤ p) (hpx : p ≤ x) (hxx : x ≤ x') :
    integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x' ≤
      (25 / 12 + Real.log x) / x := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x / p := (one_le_div hp0).2 hpx
  have h2 : 1 ≤ x' / p := (one_le_div hp0).2 (hpx.trans hxx)
  rw [log_eq_lem_68 h1, log_eq_lem_68 h2]
  have h_log_hyp_282 : Real.log (x / p) ≤ Real.log x := by
    rw [Real.log_div hx0.ne' hp0.ne']
    linarith [Real.log_nonneg hp]
  have hnn : 0 ≤ (25 / 12 + Real.log (x' / p)) / x' :=
    div_nonneg (by linarith [Real.log_nonneg h2]) (by linarith)
  have : (25 / 12 + Real.log (x / p)) / x ≤ (25 / 12 + Real.log x) / x :=
    div_le_div_of_nonneg_right (by linarith) hx0.le
  linarith

theorem convex_measure_prop_lem_684 {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_coeff_eq_hyp_48 : ConvexMeasureNs2038 sh) {𝒬 : Set ℕ} (val_fld_2712 : ConvexMeasureNs1848 𝒬) {δ : ℝ} (hδ : 0 < δ) (prop_fld_1140 : δ ≤ 1 / 2)
    (h : ConvexMeasureNs632 sh 𝒬 δ) : ZetaLSeriesNs38 δ := by
  classical
  obtain ⟨A, hA1, hCB⟩ := h
  obtain ⟨B, hB⟩ := val_fld_2712.convex_measure_exists_lem_522 (by linarith : (0 : ℝ) < A)
  obtain ⟨C, hC⟩ := hCB B
  set F := h_coeff_eq_hyp_48.2.2.toFinset with hF
  set M := ∑ p ∈ F, Real.log p with hM
  have prop_fld_1538 : 0 ≤ M := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨Fintype.card Γ * C + M * (49 / 12), ?_⟩
  filter_upwards [hB, hC, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((F.sup id : ℕ) : ℝ)]
    with x hxB hxC hx2 hxF
  obtain ⟨q, h_step_hyp_28438, h_mem_hyp_18, h_step_hyp_45578⟩ := hxB
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxA : x ≤ x ^ A := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hA1
  have hxq : x ≤ (q : ℝ) := hxA.trans h_mem_hyp_18
  have norm_le_lem_540 : (2 : ℝ) ≤ q := hx2.trans hxq
  have hxx : x ≤ q * x := by nlinarith
  refine ⟨q * x, by nlinarith, fun S hS => ?_⟩
  have h_log_hyp_70 : Real.log (q * x / x) = Real.log q := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
  rw [h_log_hyp_70]
  set b : ℕ → ℝ := fun p =>
    integralDef_44 (x / p) / x - integralDef_44 (q * x / p) / (q * x) with hb
  have h_step_hyp_47000 : ∀ p ∈ S, 0 ≤ b p := fun p hp =>
    convex_measure_le_lem_234 hx1 hxx (Nat.cast_pos.2 (hS p hp).pos)
  have hsplit : ∑ p ∈ S, Real.log p * b p =
      ∑ c, ∑ p ∈ S, sh c p * Real.log p * b p +
        ∑ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have h_step_hyp_13042 : ∑ c, ∑ p ∈ S, sh c p * Real.log p * b p ≤
      4 * Real.log q + Fintype.card Γ * C * x ^ (-δ) := by
    refine (Finset.sum_le_sum fun c _ => hxC q h_step_hyp_28438 h_mem_hyp_18 h_step_hyp_45578 c S hS).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hcompl : ∑ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) ≤ M * (49 / 12 * x ^ (-δ)) := by
    have matrix_linear_exists_lem_288 : ∀ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) ≤
        if p ∈ F then Real.log p * ((25 / 12 + Real.log x) / x) else 0 := by
      intro p hp
      have hpr := hS p hp
      have hlb : 0 ≤ Real.log p * b p := mul_nonneg (Real.log_natCast_nonneg p) (h_step_hyp_47000 p hp)
      have hc := h_coeff_eq_hyp_48.prime_sum_le_lem p
      simp only [hpr, ite_true] at hc
      split_ifs with h_step_hyp_43114
      · have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast Finset.le_sup (f := id) h_step_hyp_43114) hxF
        have hb' : b p ≤ (25 / 12 + Real.log x) / x :=
          log_le_lem_802 (by exact_mod_cast hpr.one_lt.le) hpx hxx
        calc (1 - ∑ c, sh c p) * (Real.log p * b p) ≤ 1 * (Real.log p * b p) :=
              mul_le_mul_of_nonneg_right hc.2 hlb
          _ ≤ Real.log p * ((25 / 12 + Real.log x) / x) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left hb' (Real.log_natCast_nonneg p)
      · have h1 : ∑ c, sh c p = 1 := by
          by_contra coeff_ne_zero_of_val_lem
          exact h_step_hyp_43114 (h_coeff_eq_hyp_48.2.2.mem_toFinset.2 ⟨hpr, coeff_ne_zero_of_val_lem⟩)
        rw [h1, sub_self, zero_mul]
    refine (Finset.sum_le_sum matrix_linear_exists_lem_288).trans ?_
    rw [Finset.sum_ite_mem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ =>
      mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (by linarith [Real.log_nonneg hx1]) hx0.le)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (log_le_lem_744 hx1 prop_fld_1140) prop_fld_1538
  have hgoal : ∑ p ∈ S, Real.log p * b p ≤
      4 * Real.log q + (Fintype.card Γ * C + M * (49 / 12)) * x ^ (-δ) := by
    rw [hsplit]
    nlinarith [h_step_hyp_13042, hcompl]
  exact hgoal

end AnalyticZeroFree
