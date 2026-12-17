import Proofs.Measure.MeasureMvpolyComplexNeZero2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace MeasureComplexNs9

theorem log_le_of_complex_lem {ι : Type} [Fintype ι] {v w : ι → ℂ} (hw : 0 < aux_sym_1914 w) (h : 16 * aux_sym_1914 (v - w) ≤ aux_sym_1914 w) :
    |Real.log (aux_sym_1914 v) - Real.log (aux_sym_1914 w)| ≤ 1 := by
  have h1 : aux_sym_1914 v ≤ 2 * aux_sym_1914 w + 2 * aux_sym_1914 (v - w) := by simpa using aux_le_lem_8518 w (v - w)
  have h2 : aux_sym_1914 w ≤ 2 * aux_sym_1914 v + 2 * aux_sym_1914 (v - w) := by
    have e : aux_sym_1914 ((-1 : ℂ) • (v - w)) = aux_sym_1914 (v - w) := by simp only [aux_eq_lem_2454, norm_neg, norm_one, one_pow, one_mul]
    simpa [← e] using aux_le_lem_8518 v ((-1 : ℂ) • (v - w))
  have aux_sym_6589 : 0 < aux_sym_1914 v := by linarith
  have he := Real.exp_one_gt_d9
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ 5 / 2 * y → Real.log x - Real.log y ≤ 1 := fun {x y} hx hy hxy => by
    rw [← Real.log_div hx.ne' hy.ne', Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [key hw aux_sym_6589 (by linarith)], key aux_sym_6589 hw (by linarith)⟩

end MeasureComplexNs9

theorem aux_lem_15867 : auxDef_5862 := by
  rintro - sh aux_sym_10411 fl n X _ U B hU ⟨k, W, hW, hB⟩
  obtain ⟨a, A, hA, ha⟩ := le_of_complex_lem_78 fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, c, hc, C, hC, hb⟩ := dist_norm_le_of_complex_lem_4 sh aux_sym_10411 hU hW
  obtain ⟨K, hK, h_step_10229⟩ := aux_le_lem_6205 U.Δ (a := 1) (b := a + 1 + b) (by omega)
  obtain ⟨L, hL, h_step_36174⟩ := aux_le_lem_6205 U.Δ (a := a) (b := (a + 1) * 2) (by omega)
  set M : ℝ := 16 * k * C ^ 2 * L * A with hM
  have aux_sym_7333 : 0 ≤ M := by positivity
  obtain ⟨d, hd, hdc, h_step_53173⟩ : ∃ d : ℝ, 0 < d ∧ d * K ≤ c ∧ d * (M + 1) ≤ 1 :=
    ⟨min (c / K) (1 / (M + 1)), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨a + 1 + b, d, hd, fun ξ r σ hσ hr ζ hζ => ?_⟩
  change r ≤ d * aux_sym_177 U.Δ ξ ^ (a + 1 + b) at hr
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  obtain ⟨h_step_17463, h_step_46503⟩ := hσ.2.2 ξ hξ
  have hρ : 0 < aux_sym_177 U.Δ ξ := (mvpoly_eval_iff_lem_2 _ _).2 (h_step_46503 ▸ hU.2.1 _ h_step_17463)
  have hrc : r ≤ c * aux_sym_177 U.Δ ξ := by
    calc r ≤ d * (K * aux_sym_177 U.Δ ξ ^ 1) := hr.trans (mul_le_mul_of_nonneg_left (h_step_10229 ξ) hd.le)
      _ = d * K * aux_sym_177 U.Δ ξ := by ring
      _ ≤ c * aux_sym_177 U.Δ ξ := by gcongr
  have hdiff : ‖(fun i => W i (σ ζ)) - fun i => W i (σ ξ)‖ ≤ C * d * aux_sym_177 U.Δ ξ ^ (a + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine le_of_mul_le_mul_left ((hb ξ r σ hσ hrc i ζ hζ).trans ?_) (pow_pos hρ b)
    calc C * ‖ζ - ξ‖ ≤ C * (d * aux_sym_177 U.Δ ξ ^ (a + 1 + b)) := by
          gcongr
          exact (mem_ball_iff_norm.1 hζ).le.trans hr
      _ = _ := by ring
  rw [(hB _ h_step_17463).2, (hB _ (hσ.2.2 ζ hζ).1).2]
  have hpos := (hB _ h_step_17463).1
  refine MeasureComplexNs9.log_le_of_complex_lem hpos ?_
  have aux_sym_8976 : aux_sym_177 U.Δ ξ ^ a ≤ A * aux_sym_273 W (σ ξ) := by simpa only [h_step_46503] using ha _ h_step_17463
  have h_step_12493 : d ^ 2 * M ≤ 1 := by nlinarith [mul_nonneg hd.le aux_sym_7333]
  calc 16 * aux_sym_1914 ((fun i => W i (σ ζ)) - fun i => W i (σ ξ))
      ≤ 16 * (k * (C * d * aux_sym_177 U.Δ ξ ^ (a + 1)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((norm_le_lem_320 _).trans ?_) (by norm_num)
        rw [Fintype.card_fin]
        gcongr
    _ = 16 * k * C ^ 2 * d ^ 2 * aux_sym_177 U.Δ ξ ^ ((a + 1) * 2) := by ring
    _ ≤ 16 * k * C ^ 2 * d ^ 2 * (L * (A * aux_sym_273 W (σ ξ))) := by
        gcongr
        exact (h_step_36174 ξ).trans (by gcongr)
    _ = d ^ 2 * M * aux_sym_273 W (σ ξ) := by ring
    _ ≤ aux_sym_273 W (σ ξ) := mul_le_of_le_one_left hpos.le h_step_12493

end aux_sym_5167.aux_sym_7962.AuxNs362
