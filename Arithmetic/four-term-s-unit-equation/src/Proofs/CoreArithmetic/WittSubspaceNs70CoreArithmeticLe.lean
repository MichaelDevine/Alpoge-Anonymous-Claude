module
public import Proofs.CoreArithmetic.Arithmetic2Mono

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_le_lem_5896 {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have h_step_hyp_14074 : s ≤ s * w := le_mul_of_one_le_right hs hw
  have h_eq_hyp_7516 : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) h_eq_hyp_7516)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have core_arithmetic_eq_lem_23628 : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have h_step_hyp_60940 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) h_step_hyp_60940
  have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith

theorem core_arithmetic_le_lem_6540 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have h_le_hyp_3500 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have h_le_hyp_12952 : 0 ≤ d * κ := by positivity
  have val_fld_650 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 h_le_hyp_12952
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h7 h0
  have h_eq_hyp_32 := mul_le_mul_of_nonneg_left val_fld_650 h0
  have h_step_hyp_48100 := mul_nonneg h0 hS0
  nlinarith

theorem abs_sum_le_lem_26 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, SchemesCurvesNs400 d κ (i + 1) ≤ SchemesCurvesNs400 d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : SchemesCurvesNs400 d κ (j + 1 + 1) = 8 * d * SchemesCurvesNs400 d κ (j + 1) := by unfold SchemesCurvesNs400; ring
    have := Nat.le_mul_of_pos_left (SchemesCurvesNs400 d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem core_arithmetic_le_lem_1054 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : SchemesCurvesNs400 d κ i ≤ SchemesCurvesNs400 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem core_arithmetic_le_lem_6502 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ SchemesCurvesNs400 d κ (j + 1) := by
  have := core_arithmetic_le_lem_1054 hd κ (show 1 ≤ j + 1 by omega)
  rwa [SchemesCurvesNs400, pow_one] at this

theorem core_arithmetic_le_lem_5746 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ polynomial_rings_eq_lem_3802 d r s l m κ ∧ 50 * d ≤ polynomial_rings_eq_lem_3802 d r s l m κ ∧ ∀ j < d + 1, absSumAbsDef d s l m κ j ≤ polynomial_rings_eq_lem_3802 d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1) := by unfold MatrixLinearNs1090; positivity
  have h2 : 100 * d * r ^ 4 ≤ polynomial_rings_eq_lem_3802 d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1) ≤ polynomial_rings_eq_lem_3802 d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (core_arithmetic_le_lem_1054 hd κ hj.le)

theorem core_arithmetic_eq_lem_23592 (d r s l m κ : ℕ) (ω : ArtinGaloisFramesNs r → ℝ) {J : ℝ} (matrix_eq_zero_lem_168 : 0 < J) (j : ℕ) :
    artinGaloisDef_1432 d r s l m κ (fun x => ω x / J) j = artinGaloisDef_1432 d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [artinGaloisDef_1432]; ring
  | succ j => simp only [artinGaloisDef_1432, max_div_div_right matrix_eq_zero_lem_168.le]; ring

theorem core_arithmetic_le_lem_5100 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : ArtinGaloisFramesNs r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ artinGaloisDef_1432 d r s l m κ ω j := by
  have h1 := h ArtinGaloisFramesNs.absDef_20
  have h2 := h ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
  have h3 := h ArtinGaloisFramesNs.polynomial_rings_exists_lem_10
  have h4 := h ArtinGaloisFramesNs.artinGaloisDef_44
  have h5 := h ArtinGaloisFramesNs.c
  have core_arithmetic_eq_lem_23628 := h ArtinGaloisFramesNs.m
  have h7 : 0 ≤ max (ω ArtinGaloisFramesNs.a) (max (ω ArtinGaloisFramesNs.b) (ω ArtinGaloisFramesNs.c)) := (h ArtinGaloisFramesNs.a).trans (le_max_left _ _)
  have h_dvd_hyp_98 : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [artinGaloisDef_1432]; positivity
  | succ j => simp only [artinGaloisDef_1432]; positivity

theorem core_arithmetic_le_lem_3250 (d t : ℕ) : 8 * d ≤ matrixLinearDef_1332 d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold matrixLinearDef_1332
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem core_arithmetic_le_lem_5114 (s d t : ℕ) : 2 * s + 1 ≤ idealNormIdealDiscrDef_2 s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold idealNormIdealDiscrDef_2
  rw [mul_assoc]
  omega

end Arithmetic2.WittSubspaceNs70
