import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegralFinrankLe
import Proofs.Measure.MeasurableMeasureIntegrable42

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasurableMeasureNs36 aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureComplexNs
  aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureIntegralNs30 aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasurableMeasureNs44
  aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureMatrixNs11

private lemma exp_le_lem_312 {k l t : ℝ} (hk : 0 < k) (hl : 0 < l) (ht : 0 ≤ t) :
    (1 + t) ^ k ≤ (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (l / 16 * t) := by
  set a := min 1 (l / (16 * k))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have aux_sym_4153 : a ≤ 1 := min_le_left _ _
  have hak : a * k ≤ l / 16 := by
    have : a ≤ l / (16 * k) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h1 : 1 + t ≤ a⁻¹ * Real.exp (a * t) := by
    have := Real.add_one_le_exp (a * t)
    rw [le_inv_mul_iff₀ ha]
    nlinarith
  calc (1 + t) ^ k ≤ (a⁻¹ * Real.exp (a * t)) ^ k := Real.rpow_le_rpow (by positivity) h1 hk.le
    _ = a⁻¹ ^ k * Real.exp (a * t * k) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    _ ≤ a⁻¹ ^ k * Real.exp (l / 16 * t) := by
        have := mul_le_mul_of_nonneg_right hak ht
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

private lemma exp_le_lem_142 {n : ℕ} {k l ε : ℝ} (hk : 0 < k) (hl : 0 < l) (hε0 : 0 < ε) (hε : ε ≤ 1) {y z : AuxStruct22 n}
    (hz : z ∈ ball y 1) :
    Real.exp (-(l / 4 * aux_sym_1914 z)) * (aux_sym_1914 z + ε ^ 2) ^ k ≤
      (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
  set t := aux_sym_1914 z
  have ht : 0 ≤ t := aux_sym_6697 z
  have hzt := norm_le_lem_319 z
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h1 : (t + ε ^ 2) ^ k ≤ (1 + t) ^ k := Real.rpow_le_rpow (by positivity) (by linarith) hk.le
  have h2 := exp_le_lem_312 hk hl ht
  have hd : ‖y‖ - 1 ≤ ‖z‖ := by
    have := abs_norm_sub_norm_le y z
    have hz' : ‖y - z‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hz
    linarith [(abs_le.1 this).2]
  have hs : l / 8 * ‖y‖ ^ 2 - 3 * l / 8 ≤ 3 * l / 16 * t := by
    have hzs : 3 * l / 16 * ‖z‖ ^ 2 ≤ 3 * l / 16 * t := by nlinarith
    by_cases hr : 1 ≤ ‖y‖
    · have : (‖y‖ - 1) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) hd 2
      nlinarith [sq_nonneg (‖y‖ - 3)]
    · have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      nlinarith [mul_le_mul_of_nonneg_left hy1 hl.le]
  calc Real.exp (-(l / 4 * t)) * (t + ε ^ 2) ^ k
      ≤ Real.exp (-(l / 4 * t)) * ((min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (l / 16 * t)) := by
        gcongr
        exact h1.trans h2
    _ = (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (-(3 * l / 16 * t)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8 + -(l / 8) * ‖y‖ ^ 2) := by
        gcongr
        linarith
    _ = _ := by rw [Real.exp_add]; ring


private lemma aux_le_lem_3570 {n : ℕ} {l c k ε : ℝ} {v : AuxStruct22 n → ℝ} {g h : AuxStruct22 n → ℂ} {y z : AuxStruct22 n}
    (hk : 0 < k) (hl : 0 < l) (hε0 : 0 < ε) (aux_sym_3785 : ε ≤ 1) (hz : z ∈ ball y 1)
    (hgb : ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c) (h_step_5611 : 1 / 4 ≤ aux_sym_1914 z → g z = 0) :
    ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
      2 * ((min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)) * Real.exp (-(l / 8) * ‖y‖ ^ 2) *
        (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2)))) := by
  set D := (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)
  have hsq : ‖h z‖ ^ 2 ≤ 2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2 := by
    have : ‖h z‖ ≤ ‖g z‖ + ‖g z - h z‖ := by
      calc ‖h z‖ = ‖g z - (g z - h z)‖ := by congr 1; ring
        _ ≤ ‖g z‖ + ‖g z - h z‖ := norm_sub_le _ _
    calc ‖h z‖ ^ 2 ≤ (‖g z‖ + ‖g z - h z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ ≤ 2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2 := by nlinarith [sq_nonneg (‖g z‖ - ‖g z - h z‖)]
  have hg1 : ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
    by_cases h_step_22834 : g z = 0
    · rw [h_step_22834, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have hN : aux_sym_1914 z < 1 / 4 := by
        by_contra hN
        exact h_step_22834 (h_step_5611 (le_of_not_gt hN))
      have h_step_45960 : ‖z‖ ^ 2 < 1 / 4 := (norm_le_lem_319 z).trans_lt hN
      have aux_sym_10234 : ‖z‖ < 1 / 2 := by nlinarith [norm_nonneg z]
      have hyz : ‖y‖ < 3 / 2 := by
        have := abs_norm_sub_norm_le y z
        have hz' : ‖y - z‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hz
        linarith [(abs_le.1 this).2]
      have h_step_23409 : 1 ≤ Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
        rw [← Real.exp_add]
        have h_step_8918 : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
        exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h_step_8918 hl.le])
      calc ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c := hgb
        _ = Real.exp c * 1 := (mul_one _).symm
        _ ≤ Real.exp c * (Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left h_step_23409 (Real.exp_pos _).le
        _ = Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by ring
  have hpos : 0 < aux_sym_1914 z + ε ^ 2 := add_pos_of_nonneg_of_pos (aux_sym_6697 z) (pow_pos hε0 2)
  have hsplit : Real.exp (-v z) = Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2))) *
      (Real.exp (-(l / 4 * aux_sym_1914 z)) * (aux_sym_1914 z + ε ^ 2) ^ k) := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h_step_31253 := exp_le_lem_142 hk hl hε0 aux_sym_3785 hz
  have hg2 : ‖g z - h z‖ ^ 2 * Real.exp (-v z) ≤
      D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2)))) := by
    rw [hsplit]
    have hq : 0 ≤ ‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2))) := by
      positivity
    calc ‖g z - h z‖ ^ 2 * (Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2))) *
          (Real.exp (-(l / 4 * aux_sym_1914 z)) * (aux_sym_1914 z + ε ^ 2) ^ k))
        = (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2)))) *
          (Real.exp (-(l / 4 * aux_sym_1914 z)) * (aux_sym_1914 z + ε ^ 2) ^ k) := by ring
      _ ≤ (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2)))) *
          (D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left h_step_31253 hq
      _ = _ := by ring
  have h_step_31288 : ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
      2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2)))) := by
    have he := Real.exp_pos (-v z)
    have : ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * (‖g z‖ ^ 2 * Real.exp (-v z)) + 2 * (‖g z - h z‖ ^ 2 * Real.exp (-v z)) := by
      calc ‖h z‖ ^ 2 * Real.exp (-v z)
          ≤ (2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2) * Real.exp (-v z) :=
            mul_le_mul_of_nonneg_right hsq he.le
        _ = _ := by ring
    linarith
  exact h_step_31288

theorem aux_lem_30869 : AuxNs1213 := by
  intro hL hH hP h_step_21739 h_step_14123 hS n l Λ hn hl
  obtain ⟨aux_sym_2308, hCS⟩ := hS n
  obtain ⟨K, hK0, hK⟩ := deriv_norm_le_lem_2 (n := n)
  set c : ℝ := |aux_sym_2308| * |Λ|
  have hc : 0 ≤ c := by positivity
  set A : ℝ := Real.exp c * (c / 2 + K) ^ 2
  have hA : 0 ≤ A := by positivity
  set M : ENNReal := measureIntegralDistDef n l A
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_1084 : M ≠ ⊤ := by
    simp only [M, measureIntegralDistDef]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩)
    exact (aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasurableMeasureNs67.integral_dist_lt_lem_2 (n := n)
      (by linarith) (by linarith)).ne
  have h_step_50112 : 2 * M ≠ ⊤ := ENNReal.mul_ne_top (by simp) h_step_1084
  set V : ℝ := volume.real (ball (0 : AuxStruct22 n) 1)
  have hV : 0 < V := by
    simp only [V, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set k : ℝ := (n : ℝ) + 1 / 2
  have hk : 0 < k := by positivity
  set D : ℝ := (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)
  have hD : 0 ≤ D := by positivity
  set E : ℝ := Real.exp (|Λ| * n)
  have hE : 0 < E := Real.exp_pos _
  set σ2 : ℝ := 4 * E / V
  have hσ2 : 0 < σ2 := by positivity
  set B : ℝ := 2 * Real.exp c * Real.exp (l / 2) * V + 2 * D * (2 * M).toReal
  have hB : 0 ≤ B := by positivity
  refine ⟨σ2 * (E / V) * B, ?_⟩
  intro R hR v aux_sym_6589 h_step_2902
  have hax : aux_sym_1914 (aux_decl_1015 (⟨0, hn⟩ : Fin n)) = 1 := by
    unfold aux_sym_1914 aux_decl_1015
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hΛ : l ≤ Λ := by
    have h0 := h_step_2902 0 (mem_ball_self (by linarith)) (aux_decl_1015 ⟨0, hn⟩)
    rw [hax] at h0
    linarith [h0.1, h0.2]
  have h_step_24673 : 0 < Λ := hl.trans_le hΛ
  have h_step_17713 : |Λ| = Λ := abs_of_pos h_step_24673
  have h_step_49090 : ball (0 : AuxStruct22 n) 3 ⊆ ball 0 R := ball_subset_ball hR
  obtain ⟨P, hPc, hPb⟩ := hCS v Λ (aux_sym_6589.mono h_step_49090) fun y hy u => abs_le.2
    ⟨by have := (h_step_2902 y (h_step_49090 hy) u).1; nlinarith [aux_sym_6697 u], (h_step_2902 y (h_step_49090 hy) u).2⟩
  have h_step_22719 : ∀ y ∈ ball (0 : AuxStruct22 n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧
      ∀ u, ‖aux_sym_1609 P y u‖ ≤ c * ‖y‖ * ‖u‖ := by
    intro y hy
    obtain ⟨h1, h2⟩ := hPb y hy
    have h_step_10688 : aux_sym_2308 * Λ ≤ c := by
      simp only [c, h_step_17713]
      exact mul_le_mul_of_nonneg_right (le_abs_self aux_sym_2308) h_step_24673.le
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right h_step_10688 (sq_nonneg _)), fun u => (h2 u).trans ?_⟩
    have := mul_nonneg (norm_nonneg y) (norm_nonneg u)
    calc aux_sym_2308 * Λ * ‖y‖ * ‖u‖ = aux_sym_2308 * Λ * (‖y‖ * ‖u‖) := by ring
      _ ≤ c * (‖y‖ * ‖u‖) := mul_le_mul_of_nonneg_right h_step_10688     this
      _ = c * ‖y‖ * ‖u‖ := by ring
  obtain ⟨aux_sym_4448, hgb, h_step_5611, hg0⟩ := norm_exp_eq_zero_of_complex_lem hPc hc hK0 hK h_step_22719
  set g := aux_sym_5549 P
  have aux_sym_8786 : ContDiff ℝ ∞ g := of_complex_dist_lem_3 hPc
  have hex : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ h : AuxStruct22 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      aux_sym_127 (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * aux_sym_1914 y + ((n : ℝ) + 1 / 2) * Real.log (aux_sym_1914 y + ε ^ 2)) ≤ 2 * M :=
    fun ε hε => complex_deriv_le_of_exp_lem hL hP h_step_14123 hl (by linarith) hA hε.1 aux_sym_6589
      (fun y hy u => (h_step_2902 y hy u).1) aux_sym_8786.contDiffOn (fun y _ j => aux_sym_4448 y j)
  have h_step_12876 : g 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hg0
    simp at hg0
  obtain ⟨ε, hε, h, hh, h_step_42243, h0⟩ := complex_deriv_le_of_continuous_lem_2 hH hn (by linarith : (1 : ℝ) < R) hl.le
    (aux_sym_6589.continuousOn.continuousAt (ball_mem_nhds 0 (by linarith))) aux_sym_8786.continuous.continuousAt h_step_12876 h_step_50112 hex
  have h_step_15177 : ContinuousOn h (ball 0 R) := hh.continuousOn
  have hvc : ContinuousOn v (ball 0 R) := aux_sym_6589.continuousOn
  have hsub : ∀ y ∈ ball (0 : AuxStruct22 n) (R - 1), closedBall y 1 ⊆ ball (0 : AuxStruct22 n) R := by
    intro y hy z hz
    rw [mem_ball_zero_iff] at hy ⊢
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ < R := by linarith
  set f : AuxStruct22 n → ℝ := fun z => ‖h z‖ ^ 2 * Real.exp (-v z)
  have aux_sym_706 : ∀ z, 0 ≤ f z := fun z => by simp only [f]; positivity
  have hfc : ContinuousOn f (ball 0 R) :=
    (h_step_15177.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hvc.neg)
  have hfi : ∀ y ∈ ball (0 : AuxStruct22 n) (R - 1), IntegrableOn f (ball y 1) := fun y hy =>
    ((hfc.mono (hsub y hy)).integrableOn_compact (isCompact_closedBall y 1)).mono_set ball_subset_closedBall
  have h_step_47938 : ∀ y ∈ ball (0 : AuxStruct22 n) (R - 1), f y * V ≤ E * ∫ z in ball y 1, f z := by
    intro y hy
    have hW := norm_exp_of_complex_lem_6 hL hH hP isOpen_ball hh aux_sym_6589 (fun x hx u => (h_step_2902 x hx u).2) y
    have h_step_16388 : ContinuousOn (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * aux_sym_1914 (z - y))) (closedBall y 1) :=
      ((h_step_15177.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn (hvc.neg.add (continuousOn_const.mul
        ((aux_lem_2878 (n := n)).continuous.comp (continuous_id.sub continuous_const)).continuousOn)))).mono
        (hsub y hy)
    have h1 := measure_integral_le_of_continuous_lem one_pos hW h_step_16388 (hsub y hy)
    have h_step_22255 : ‖h y‖ ^ 2 * Real.exp (-v y + Λ * aux_sym_1914 (y - y)) = f y := by
      simp [f, aux_sym_1914]
    rw [h_step_22255] at h1
    refine h1.trans ?_
    have h_step_34015 : IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * aux_sym_1914 (z - y))) (ball y 1) :=
      (h_step_16388.integrableOn_compact (isCompact_closedBall y 1)).mono_set ball_subset_closedBall
    rw [← integral_const_mul]
    refine setIntegral_mono_on h_step_34015 ((hfi y hy).const_mul E) measurableSet_ball fun z hz => ?_
    have hd : aux_sym_1914 (z - y) ≤ n := by
      have := norm_le_lem_320 (z - y)
      have hz' : ‖z - y‖ < 1 := by rw [← dist_eq_norm]; exact hz
      have : ‖z - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - y)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have he : Real.exp (Λ * aux_sym_1914 (z - y)) ≤ E := by
      simp only [E, h_step_17713]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd h_step_24673.le)
    simp only [f]
    rw [Real.exp_add]
    calc ‖h z‖ ^ 2 * (Real.exp (-v z) * Real.exp (Λ * aux_sym_1914 (z - y)))
        = (‖h z‖ ^ 2 * Real.exp (-v z)) * Real.exp (Λ * aux_sym_1914 (z - y)) := by ring
      _ ≤ (‖h z‖ ^ 2 * Real.exp (-v z)) * E := mul_le_mul_of_nonneg_left he (by positivity)
      _ = E * (‖h z‖ ^ 2 * Real.exp (-v z)) := by ring
  have h_step_37003 : ∀ y ∈ ball (0 : AuxStruct22 n) (R - 1),
      ∫ z in ball y 1, f z = (∫⁻ z in ball y 1, ENNReal.ofReal (f z)).toReal := fun y hy =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall aux_sym_706) (hfi y hy).aestronglyMeasurable
  have h_step_20301 : (0 : AuxStruct22 n) ∈ ball (0 : AuxStruct22 n) (R - 1) := mem_ball_self (by linarith)
  have hfz : 1 / 4 ≤ f 0 := by
    have h4 : ‖g 0‖ ^ 2 ≤ 4 * ‖h 0‖ ^ 2 := by nlinarith [norm_nonneg (g 0)]
    have he := Real.exp_pos (-v 0)
    simp only [f]
    nlinarith
  have aux_sym_8976 : V / (4 * E) ≤ (∫⁻ z in ball (0 : AuxStruct22 n) 1, ENNReal.ofReal (f z)).toReal := by
    have h1 := h_step_47938 0 h_step_20301
    rw [h_step_37003 0 h_step_20301] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set σ := Real.sqrt σ2
  have hσ : σ ^ 2 = σ2 := Real.sq_sqrt hσ2.le
  have aux_sym_3318 : ∀ z, ‖(σ : ℂ) * h z‖ ^ 2 * Real.exp (-v z) = σ2 * f z := fun z => by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hσ]
    ring
  refine ⟨fun z => (σ : ℂ) * h z, hh.const_mul _, ?_, ?_⟩
  · unfold aux_sym_127
    simp_rw [aux_sym_3318]
    rw [show (fun z => ENNReal.ofReal (σ2 * f z)) = fun z => ENNReal.ofReal σ2 * ENNReal.ofReal (f z) from
      funext fun z => ENNReal.ofReal_mul hσ2.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    set X := ∫⁻ z in ball (0 : AuxStruct22 n) 1, ENNReal.ofReal (f z)
    by_cases hX : X = ⊤
    · rw [hX, ENNReal.mul_top (by simpa using hσ2)]
      exact le_top
    · rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_mul hσ2.le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) = σ2 * (V / (4 * E)) := by simp only [σ2]; field_simp
        _ ≤ σ2 * X.toReal := mul_le_mul_of_nonneg_left aux_sym_8976 hσ2.le
  · intro y hy
    rw [aux_sym_3318]
    have aux_sym_2202 : ∀ z ∈ ball y 1, ENNReal.ofReal (f z) ≤ ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) +
        ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal (‖g z - h z‖ ^ 2 *
          Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2)))) := by
      intro z hz
      have h_step_31288 := aux_le_lem_3570 (h := h) hk hl hε.1 hε.2 hz (hgb z) (h_step_5611 z)
      calc ENNReal.ofReal (f z) ≤ ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
            2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2))))) := ENNReal.ofReal_le_ofReal h_step_31288
        _ ≤ _ := by
          refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
          congr 1
          exact ENNReal.ofReal_mul (by positivity)
    have hvol : volume (ball y (1 : ℝ)) = ENNReal.ofReal V := by
      rw [Measure.addHaar_ball_center]
      simp only [V, Measure.real]
      rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have aux_sym_5952 : (∫⁻ z in ball y 1, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
      calc (∫⁻ z in ball y 1, ENNReal.ofReal (f z))
          ≤ ∫⁻ z in ball y 1, (ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2)))) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2))) :=
            setLIntegral_mono' measurableSet_ball fun z hz => (aux_sym_2202 z hz).trans (le_of_eq (add_comm _ _))
        _ = ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * (∫⁻ z in ball y 1, ENNReal.ofReal (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * aux_sym_1914 z + k * Real.log (aux_sym_1914 z + ε ^ 2))))) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * volume (ball y (1 : ℝ)) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              setLIntegral_const]
        _ ≤ ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * (2 * M) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal V := by
            rw [hvol]
            gcongr
            exact (lintegral_mono_set (ball_subset_closedBall.trans (hsub y hy))).trans h_step_42243
        _ = ENNReal.ofReal (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
            rw [← ENNReal.ofReal_toReal h_step_50112, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            simp only [B]
            ring
    have hJ' := ENNReal.toReal_le_of_le_ofReal (by positivity) aux_sym_5952
    have h1 := h_step_47938 y hy
    rw [h_step_37003 y hy] at h1
    have hfy : f y ≤ E / V * (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hV]
      nlinarith
    calc σ2 * f y ≤ σ2 * (E / V * (B * Real.exp (-(l / 8) * ‖y‖ ^ 2))) := mul_le_mul_of_nonneg_left hfy hσ2.le
      _ = σ2 * (E / V) * B * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by ring

end aux_sym_5167.AuxNs5459
