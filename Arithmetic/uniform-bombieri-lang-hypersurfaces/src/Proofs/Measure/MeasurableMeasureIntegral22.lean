import Proofs.Measure.MeasureMatrixComplex
import Proofs.Calculus.ComplexDerivEventuallyEq
import Proofs.Measure.MeasurableMeasureIntegrableLe3

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasurableMeasureNs36

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureComplexNs4
  aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureMatrixNs11

variable {n : ℕ}

def auxDef_1848 (A : ℝ) (y : AuxStruct22 n) : ℝ := if aux_sym_1914 y < 1 / 16 then A * aux_sym_1914 y else if aux_sym_1914 y < 1 then A else 0

theorem aux_sym_6697 (y : AuxStruct22 n) : 0 ≤ aux_sym_1914 y := Finset.sum_nonneg fun i _ => by positivity

theorem norm_le_lem_319 (y : AuxStruct22 n) : ‖y‖ ^ 2 ≤ aux_sym_1914 y := by
  have h : ‖y‖ ≤ Real.sqrt (aux_sym_1914 y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = aux_sym_1914 y := Real.sq_sqrt (aux_sym_6697 y)

def measureIntegralDistDef (n : ℕ) (l A : ℝ) : ENNReal :=
  ENNReal.ofReal (4 / l * n * Real.exp (l / 4) * A) *
    ((∫⁻ y in ball (0 : AuxStruct22 n) 1, ENNReal.ofReal (aux_sym_1914 y ^ (-((n : ℝ) - 1 / 2)))) +
      ENNReal.ofReal (16 ^ ((n : ℝ) + 1 / 2)) * volume (ball (0 : AuxStruct22 n) 1))


theorem aux_le_lem_6486 {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) - 1 / 2)) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · have h1 : (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) + 1 / 2)) :=
      Real.rpow_le_rpow_of_nonpos h (by nlinarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t * t ^ (-((n : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left h1 ht
      _ = t ^ (-((n : ℝ) - 1 / 2)) := by
          rw [show -((n : ℝ) - 1 / 2) = 1 + -((n : ℝ) + 1 / 2) by ring, Real.rpow_add h, Real.rpow_one]

theorem log_le_of_measurable_exp_lem {l A ε : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hε : 0 < ε) {Ω : Set (AuxStruct22 n)}
    (h_step_54887 : MeasurableSet Ω) {F v : AuxStruct22 n → ℝ}
    (hF : ∀ y ∈ Ω, F y * Real.exp (-v y) ≤ 4 / l * n * auxDef_1848 A y) :
    aux_sym_127 Ω F (fun y => v y - l / 4 * aux_sym_1914 y + ((n : ℝ) + 1 / 2) * Real.log (aux_sym_1914 y + ε ^ 2)) ≤
      measureIntegralDistDef n l A := by
  set k : ℝ := (n : ℝ) + 1 / 2
  set c₀ : ℝ := 4 / l * n * Real.exp (l / 4) * A
  have hc₀ : 0 ≤ c₀ := by positivity
  have aux_sym_2202 : ∀ y ∈ Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * aux_sym_1914 y + k * Real.log (aux_sym_1914 y + ε ^ 2)))) ≤
      (ball (0 : AuxStruct22 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * aux_sym_1914 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y := by
    intro y hy
    have hN := aux_sym_6697 y
    have hpos : 0 < aux_sym_1914 y + ε ^ 2 := by positivity
    have hE : Real.exp (-(v y - l / 4 * aux_sym_1914 y + k * Real.log (aux_sym_1914 y + ε ^ 2))) =
        Real.exp (-v y) * (Real.exp (l / 4 * aux_sym_1914 y) * (aux_sym_1914 y + ε ^ 2) ^ (-k)) := by
      rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hX : 0 ≤ Real.exp (l / 4 * aux_sym_1914 y) * (aux_sym_1914 y + ε ^ 2) ^ (-k) := by positivity
    have hFE : F y * Real.exp (-(v y - l / 4 * aux_sym_1914 y + k * Real.log (aux_sym_1914 y + ε ^ 2))) ≤
        4 / l * n * auxDef_1848 A y * (Real.exp (l / 4 * aux_sym_1914 y) * (aux_sym_1914 y + ε ^ 2) ^ (-k)) := by
      rw [hE, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF y hy) hX
    by_cases h1 : aux_sym_1914 y < 1
    · have hy1 : y ∈ ball (0 : AuxStruct22 n) 1 := by
        rw [mem_ball_zero_iff]
        nlinarith [norm_le_lem_319 y, norm_nonneg y]
      rw [indicator_of_mem hy1]
      have aux_sym_4200 : Real.exp (l / 4 * aux_sym_1914 y) ≤ Real.exp (l / 4) := Real.exp_le_exp.2 (by nlinarith)
      by_cases h2 : aux_sym_1914 y < 1 / 16
      · refine le_add_right (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [auxDef_1848, h2, ↓reduceIte]
        have hm := aux_le_lem_6486 (n := n) hN ε
        calc 4 / l * n * (A * aux_sym_1914 y) * (Real.exp (l / 4 * aux_sym_1914 y) * (aux_sym_1914 y + ε ^ 2) ^ (-k))
            = 4 / l * n * A * Real.exp (l / 4 * aux_sym_1914 y) * (aux_sym_1914 y * (aux_sym_1914 y + ε ^ 2) ^ (-k)) := by ring
          _ ≤ 4 / l * n * A * Real.exp (l / 4) * aux_sym_1914 y ^ (-((n : ℝ) - 1 / 2)) := by gcongr
          _ = c₀ * aux_sym_1914 y ^ (-((n : ℝ) - 1 / 2)) := by ring
      · refine le_add_left (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [auxDef_1848, h2, h1, ↓reduceIte]
        have h_step_17156 : (aux_sym_1914 y + ε ^ 2) ^ (-k) ≤ 16 ^ k := by
          calc (aux_sym_1914 y + ε ^ 2) ^ (-k) ≤ (1 / 16 : ℝ) ^ (-k) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith) (neg_nonpos.2 (by positivity))
            _ = 16 ^ k := by
                rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
        calc 4 / l * n * A * (Real.exp (l / 4 * aux_sym_1914 y) * (aux_sym_1914 y + ε ^ 2) ^ (-k))
            ≤ 4 / l * n * A * (Real.exp (l / 4) * 16 ^ k) := by gcongr
          _ = c₀ * 16 ^ k := by ring
    · have h0 : F y * Real.exp (-(v y - l / 4 * aux_sym_1914 y + k * Real.log (aux_sym_1914 y + ε ^ 2))) ≤ 0 := by
        refine hFE.trans (le_of_eq ?_)
        have h2 : ¬ aux_sym_1914 y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
        simp only [auxDef_1848, h1, h2, ↓reduceIte, mul_zero, zero_mul]
      rw [ENNReal.ofReal_of_nonpos h0]
      exact bot_le
  unfold aux_sym_127 measureIntegralDistDef
  calc ∫⁻ y in Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * aux_sym_1914 y + k * Real.log (aux_sym_1914 y + ε ^ 2))))
      ≤ ∫⁻ y in Ω, (ball (0 : AuxStruct22 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * aux_sym_1914 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_mono' h_step_54887 aux_sym_2202
    _ ≤ ∫⁻ y, (ball (0 : AuxStruct22 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * aux_sym_1914 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in ball (0 : AuxStruct22 n) 1,
        (ENNReal.ofReal (c₀ * aux_sym_1914 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) :=
        lintegral_indicator measurableSet_ball _
    _ = ENNReal.ofReal c₀ * ((∫⁻ y in ball (0 : AuxStruct22 n) 1, ENNReal.ofReal (aux_sym_1914 y ^ (-((n : ℝ) - 1 / 2)))) +
        ENNReal.ofReal (16 ^ k) * volume (ball (0 : AuxStruct22 n) 1)) := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      simp only [ENNReal.ofReal_mul hc₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring

theorem complex_deriv_le_of_exp_lem (hL : matrixComplexAnalyticDef_2) (hP : auxDef_10703) (h_step_14123 : complexDerivNormDef_11) {l R A ε : ℝ}
    (hl : 0 < l) (hR : 0 < R) (hA : 0 ≤ A) (hε : 0 < ε) {v : AuxStruct22 n → ℝ}
    (aux_sym_6589 : ContDiffOn ℝ ∞ v (ball 0 R)) (h_step_2902 : ∀ y ∈ ball (0 : AuxStruct22 n) R, ∀ u, l * aux_sym_1914 u ≤ aux_sym_3547 v y u)
    {g : AuxStruct22 n → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (aux_sym_4448 : ∀ y ∈ ball (0 : AuxStruct22 n) R, ∀ j, ‖aux_sym_1609 g y (aux_decl_1015 j)‖ ^ 2 * Real.exp (-v y) ≤ auxDef_1848 A y) :
    ∃ h : AuxStruct22 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      aux_sym_127 (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * aux_sym_1914 y + ((n : ℝ) + 1 / 2) * Real.log (aux_sym_1914 y + ε ^ 2)) ≤
        2 * measureIntegralDistDef n l A := by
  set Ω : Set (AuxStruct22 n) := ball 0 R
  set k : ℝ := (n : ℝ) + 1 / 2
  set w : AuxStruct22 n → ℝ := fun y => v y + (-(l / 2)) * aux_sym_1914 y + k * Real.log (aux_sym_1914 y + ε ^ 2)
  set φ : AuxStruct22 n → ℝ := fun y => l / 4 * aux_sym_1914 y
  set F : AuxStruct22 n → ℝ := fun y => 4 / l * ∑ j, ‖aux_sym_1609 g y (aux_decl_1015 j)‖ ^ 2
  have h_step_25281 : IsOpen Ω := isOpen_ball
  have h_step_47768 : ContDiff ℝ ∞ (fun y : AuxStruct22 n => Real.log (aux_sym_1914 y + ε ^ 2)) :=
    aux_lem_2878.add contDiff_const |>.log fun y => by have := aux_sym_6697 y; positivity
  have hwc : ContDiffOn ℝ ∞ w Ω :=
    (aux_sym_6589.add (contDiffOn_const.mul aux_lem_2878.contDiffOn)).add (contDiffOn_const.mul h_step_47768.contDiffOn)
  have hw : complexDistDef_23 Ω w := by
    refine aux_lem_11343 hP h_step_25281 hwc fun y hy u => ?_
    have hvy : ContDiffAt ℝ 2 v y := (aux_sym_6589.contDiffAt (h_step_25281.mem_nhds hy)).of_le (by simp)
    have hn2 : ContDiffAt ℝ 2 (fun y : AuxStruct22 n => -(l / 2) * aux_sym_1914 y) y :=
      contDiffAt_const.mul (aux_lem_2878.contDiffAt.of_le (by simp))
    have aux_sym_7560 : ContDiffAt ℝ 2 (fun y : AuxStruct22 n => k * Real.log (aux_sym_1914 y + ε ^ 2)) y :=
      contDiffAt_const.mul (h_step_47768.contDiffAt.of_le (by simp))
    have e1 := aux_eq_lem_15540 (f := fun y => v y + -(l / 2) * aux_sym_1914 y) (hvy.add hn2) aux_sym_7560 u
    have e2 := aux_eq_lem_15540 (f := v) hvy hn2 u
    have aux_sym_7858 := aux_eq_lem_3933 ((aux_lem_2878 (n := n)).contDiffAt (x := y) |>.of_le (by simp)) (-(l / 2)) u
    have aux_sym_755 := aux_eq_lem_3933 (h_step_47768.contDiffAt (x := y) |>.of_le (by simp)) k u
    have aux_sym_6595 := log_le_lem_214 hL hε y u
    have aux_sym_8197 := (hL.2.2.2 n y u).1
    have hk : 0 ≤ k := by positivity
    simp only [w]
    rw [show (fun y => v y + -(l / 2) * aux_sym_1914 y + k * Real.log (aux_sym_1914 y + ε ^ 2)) =
      (fun y => v y + -(l / 2) * aux_sym_1914 y) + (fun y => k * Real.log (aux_sym_1914 y + ε ^ 2)) from rfl, e1,
      show (fun y => v y + -(l / 2) * aux_sym_1914 y) = v + (fun y => -(l / 2) * aux_sym_1914 y) from rfl, e2, aux_sym_7858, aux_sym_755, aux_sym_8197]
    have := h_step_2902 y hy u
    have hu := aux_sym_6697 u
    nlinarith [mul_nonneg hk aux_sym_6595]
  have hD : AuxNs4074 Ω g F φ := by
    refine ⟨hg, contDiffOn_const.mul aux_lem_2878.contDiffOn, ?_, fun y hy => ⟨?_, fun u => ⟨?_, ?_⟩⟩⟩
    · have hfd := hg.continuousOn_fderiv_of_isOpen h_step_25281 (by simp)
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
      refine (ContinuousOn.norm ?_).pow 2
      unfold aux_sym_1609
      refine ((hfd.clm_apply continuousOn_const).add
        (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).div_const 2
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    · rw [aux_eq_lem_3933 ((aux_lem_2878 (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      exact mul_nonneg (by positivity) (aux_sym_6697 u)
    · have hdiff : DifferentiableAt ℝ g y :=
        (hg.contDiffAt (h_step_25281.mem_nhds hy)).differentiableAt (by simp)
      rw [aux_eq_lem_3933 ((aux_lem_2878 (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      have := norm_le_of_complex_lem_58 hdiff u
      calc ‖aux_sym_1609 g y u‖ ^ 2 ≤ (∑ j, ‖aux_sym_1609 g y (aux_decl_1015 j)‖ ^ 2) * aux_sym_1914 u := this
        _ = F y * (l / 4 * aux_sym_1914 u) := by simp only [F]; field_simp
  obtain ⟨h, hh, h_step_42243⟩ := h_step_14123 n Ω g F φ w (aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.ComplexDerivNs12.dist_lem_8 hL hR) hw hD
  refine ⟨h, hh, ?_⟩
  have h_step_37626 : (w + φ) = fun y => v y - l / 4 * aux_sym_1914 y + k * Real.log (aux_sym_1914 y + ε ^ 2) := by
    funext y
    simp only [Pi.add_apply, w, φ]
    ring
  rw [← h_step_37626]
  refine h_step_42243.trans ?_
  gcongr
  rw [h_step_37626]
  refine log_le_of_measurable_exp_lem hl hA hε measurableSet_ball fun y hy => ?_
  calc F y * Real.exp (-v y) = 4 / l * ∑ j, ‖aux_sym_1609 g y (aux_decl_1015 j)‖ ^ 2 * Real.exp (-v y) := by
        simp only [F]
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ 4 / l * ∑ _j : Fin n, auxDef_1848 A y := by
        gcongr with j
        exact aux_sym_4448 y hy j
    _ = 4 / l * n * auxDef_1848 A y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasurableMeasureNs36
