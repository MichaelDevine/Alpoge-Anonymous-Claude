import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureIntegralNs18

variable {n : ℕ}

def auxDef_13300 (ρ : AuxStruct22 n → ℝ) (s : ℝ) (y x : AuxStruct22 n) : ℝ := (s ^ (2 * n))⁻¹ * ρ (s⁻¹ • (x - y))

def integralComplexDef_10 (ρ : AuxStruct22 n → ℝ) (s : ℝ) (f : AuxStruct22 n → ℂ) (y : AuxStruct22 n) : ℂ :=
  ∫ x, auxDef_13300 ρ s y x • f x

theorem aux_le_lem_3052 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) (s : ℝ) (y x : AuxStruct22 n) :
    0 ≤ auxDef_13300 ρ s y x :=
  mul_nonneg (inv_nonneg.2 ((even_two_mul n).pow_nonneg s)) (hρ.2.1 _)

theorem eq_zero_of_dist_lem {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) {s : ℝ} (hs : 0 < s) {y x : AuxStruct22 n}
    (h : s ≤ dist x y) : auxDef_13300 ρ s y x = 0 := by
  by_contra aux_sym_8036
  have h0 : ρ (s⁻¹ • (x - y)) ≠ 0 := fun h0 => aux_sym_8036 (by simp [auxDef_13300, h0])
  have hm := hρ.2.2.1 (subset_tsupport _ h0)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs] at hm
  rw [dist_eq_norm] at h
  have := (inv_mul_lt_iff₀ hs).1 hm
  linarith

theorem aux_eq_lem_16545 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) (s : ℝ) (y x : AuxStruct22 n) :
    auxDef_13300 ρ s y x = auxDef_13300 ρ s x y := by
  have h := hρ.2.2.2.2 (-1) (s⁻¹ • (x - y)) (by simp)
  rw [neg_one_smul, ← smul_neg, neg_sub] at h
  simp [auxDef_13300, h]

theorem continuous_lem_98 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) (s : ℝ) :
    Continuous fun p : AuxStruct22 n × AuxStruct22 n => auxDef_13300 ρ s p.1 p.2 :=
  continuous_const.mul (hρ.1.continuous.comp
    ((continuous_snd.sub continuous_fst).const_smul s⁻¹))

theorem aux_le_lem_3040 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) (s : ℝ) :
    ∃ C, ∀ y x, auxDef_13300 ρ s y x ≤ C := by
  have hcs : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hρ.1.continuous.bddAbove_range_of_hasCompactSupport hcs
  refine ⟨(s ^ (2 * n))⁻¹ * C, fun y x => ?_⟩
  exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (inv_nonneg.2 ((even_two_mul n).pow_nonneg s))

theorem integral_eq_of_norm_lem {ρ : AuxStruct22 n → ℝ} {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : AuxStruct22 n → E) (y : AuxStruct22 n) :
    ∫ x, auxDef_13300 ρ s y x • f x = ∫ ζ, ρ ζ • f (y + s • ζ) := by
  set G : AuxStruct22 n → E := fun w => auxDef_13300 ρ s y (y + w) • f (y + w) with hG
  have hfin : Module.finrank ℝ (AuxStruct22 n) = 2 * n := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]; simp [mul_comm]
  have aux_sym_5406 : 0 < s ^ (2 * n) := pow_pos hs _
  have key : ∀ ζ : AuxStruct22 n, ρ ζ • f (y + s • ζ) = (s ^ (2 * n)) • G (s • ζ) := by
    intro ζ
    simp only [hG, auxDef_13300, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [← mul_assoc, mul_inv_cancel₀ aux_sym_5406.ne', one_mul]
  have h1 : ∫ x, auxDef_13300 ρ s y x • f x = ∫ w, G w := (integral_add_left_eq_self _ y).symm
  rw [h1, integral_congr_ae (Eventually.of_forall key), integral_smul,
    Measure.integral_comp_smul, hfin, smul_smul, abs_of_pos (inv_pos.2 aux_sym_5406), mul_inv_cancel₀ aux_sym_5406.ne',
    one_smul]

theorem integral_eq_lem_93 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) {s : ℝ} (hs : 0 < s) (y : AuxStruct22 n) :
    ∫ x, auxDef_13300 ρ s y x = 1 := by
  have := integral_eq_of_norm_lem (ρ := ρ) hs (fun _ => (1 : ℝ)) y
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hρ.2.2.2.1]

theorem integral_eq_lem_98 {ρ : AuxStruct22 n → ℝ} (s t : ℝ) (y x : AuxStruct22 n) :
    ∫ z, auxDef_13300 ρ t y z * auxDef_13300 ρ s z x = ∫ z, auxDef_13300 ρ s y z * auxDef_13300 ρ t z x := by
  rw [← integral_sub_left_eq_self _ volume (y + x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e1 : y + x - z - y = x - z := by abel
  have e2 : x - (y + x - z) = z - y := by abel
  simp only [auxDef_13300, e1, e2]
  ring

end aux_sym_5167.AuxNs5459.MeasureIntegralNs18
