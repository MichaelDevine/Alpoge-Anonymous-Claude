module

public import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureNs1108

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {G P Q R Y : ConvexMeasureNs34 a}

theorem convex_measure_lt_lem_180 {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def ConvexMeasureNs880 (P R : ConvexMeasureNs34 a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : ConvexMeasureNs34 a) (c : ℝ≥0), Le G (c • R) → ConvexMeasureNs92 P G → θ * convex_measure_eq_lem_828 P G ≤ σ * convex_measure_eq_lem_828 R G

theorem ConvexMeasureNs880.mono {θ σ θ' σ' : ℝ≥0} (h : ConvexMeasureNs880 P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : ConvexMeasureNs880 P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * convex_measure_eq_lem_828 P G ≤ θ * convex_measure_eq_lem_828 P G := mul_le_mul_of_nonneg_right hθ hP.convex_measure_le_lem_910
    _ ≤ σ * convex_measure_eq_lem_828 R G := h G c hG hP
    _ ≤ σ' * convex_measure_eq_lem_828 R G := mul_le_mul_of_nonneg_right hσ (convex_measure_eq_zero_lem_752 hG).symm.convex_measure_le_lem_910

def IsSaturated (P R : ConvexMeasureNs34 a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : ConvexMeasureNs34 a, ConvexMeasureNs1172 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ ConvexMeasureNs2172 Y Q ∧ ConvexMeasureNs92 P Q ∧ ConvexMeasureNs92 R Q

variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM

theorem convex_measure_prop_lem_584 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : ConvexMeasureNs880 P R θ σ := fun G c hG hPG => by
  have h_eq_hyp_8782 := (convex_measure_eq_zero_lem_752 hG).symm
  have hr := h_eq_hyp_8782.convex_measure_le_lem_910
  have h_eq_hyp_1210 := convex_measure_le_lem_1626 hM hR hP h hG
  have h_eq_hyp_6180 := convex_measure_le_lem_1332 (h.smul (θ * 2) 2) (R.matrix_linear_eq_lem_12230.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [abs_le_lem_418 h_eq_hyp_8782, ← ConvexMeasureNs34.convex_measure_eq_lem_70, ← ConvexMeasureNs34.convex_measure_eq_lem_70, convex_measure_eq_lem_6386, ConvexMeasureNs34.convex_measure_eq_lem_70, mul_comm θ 2,
    ← ConvexMeasureNs34.convex_measure_eq_lem_70, convex_measure_eq_lem_6386, convex_measure_eq_lem_2722 (θ • P), convex_measure_eq_lem_5312 hle (convex_measure_eq_lem_7078 hPG _) h_eq_hyp_8782,
    convex_measure_eq_lem_2292] at h_eq_hyp_6180
  push_cast at h_eq_hyp_6180
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left h_eq_hyp_1210 θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem convex_measure_le_lem_3242 {ε θ σ t : ℝ≥0} (h : ConvexMeasureNs92 P R) (hle : Le (θ • P) R) (hd : ConvexMeasureNs880 P R θ σ)
    (hY : ConvexMeasureNs1172 ((ε * θ) • P) (t • R) Y) (hQ : ConvexMeasureNs2172 Y Q) (hPQ : ConvexMeasureNs92 P Q) (val_fld_3994 : ConvexMeasureNs92 R Q) :
    θ * (convex_measure_eq_lem_828 Q P - convex_measure_eq_lem_828 Y P) ≤ σ * (convex_measure_eq_lem_828 Q R - convex_measure_eq_lem_828 Y R) := by
  have h_step_hyp_31808 : ConvexMeasureNs92 Y P := hY.convex_measure_eq_lem_100 (convex_measure_eq_lem_7078 P.matrix_linear_eq_lem_12230 _) (convex_measure_eq_lem_7078 h.symm _)
  have h_step_hyp_18884 : ConvexMeasureNs92 Y R := hY.convex_measure_eq_lem_100 (convex_measure_eq_lem_7078 h _) (convex_measure_eq_lem_7078 R.matrix_linear_eq_lem_12230 _)
  obtain ⟨⟨G, hG⟩, h_step_hyp_59902⟩ := hQ.le hM
  have h_eq_hyp_2758 : ConvexMeasureNs92 G P := hG.convex_measure_eq_lem_5748 h_step_hyp_31808 hPQ.symm
  have h_step_hyp_61504 : ConvexMeasureNs92 G R := hG.convex_measure_eq_lem_5748 h_step_hyp_18884 val_fld_3994.symm
  have h₁ : Le Y ((ε + t) • R) := core_arithmetic_le_lem_86 hY (convex_measure_eq_lem_674 R ε t) (by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_70] using hle.smul ε)
  have h₂ : Le G ((p : ℝ≥0) • Y) := (zmod_eq_lem_178 hG.symm).trans h_step_hyp_59902 (convex_measure_eq_lem_284 hG.1.symm _)
  have h₃ : Le G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_70] using h₁.smul p) (convex_measure_eq_lem_284 h_step_hyp_61504 _)
  have h₄ := hd G _ h₃ h_eq_hyp_2758.symm
  rw [hG.convex_measure_eq_lem_828 h_step_hyp_31808 h_eq_hyp_2758, hG.convex_measure_eq_lem_828 h_step_hyp_18884 h_step_hyp_61504, convex_measure_eq_lem_6982 G, convex_measure_eq_lem_6982 G]
  simpa only [add_sub_cancel_left] using h₄

theorem convex_measure_le_lem_574 {ε θ σ t : ℝ≥0} (hR : R.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) (hle : Le (θ • P) R) (hd : ConvexMeasureNs880 P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : ConvexMeasureNs1172 ((ε * θ) • P) (t • R) Y) (hQ : ConvexMeasureNs2172 Y Q) (hPQ : ConvexMeasureNs92 P Q)
    (val_fld_3994 : ConvexMeasureNs92 R Q) : 2 * (p - 1) * IsZmodLePred2 (θ • P) (σ • R) R ≤ (p - 1) * (σ * convex_measure_eq_lem_828 R R - θ * convex_measure_eq_lem_828 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * convex_measure_eq_lem_828 R R - 2 * σ * θ * convex_measure_eq_lem_828 P R + θ ^ 2 * convex_measure_eq_lem_828 P P)) := by
  have h_step_hyp_31808 : ConvexMeasureNs92 Y P := hY.convex_measure_eq_lem_100 (convex_measure_eq_lem_7078 P.matrix_linear_eq_lem_12230 _) (convex_measure_eq_lem_7078 h.symm _)
  have h_step_hyp_18884 : ConvexMeasureNs92 Y R := hY.convex_measure_eq_lem_100 (convex_measure_eq_lem_7078 h _) (convex_measure_eq_lem_7078 R.matrix_linear_eq_lem_12230 _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, ConvexMeasureNs92 P Z → ConvexMeasureNs92 R Z → convex_measure_eq_lem_828 Y Z = ε * θ * convex_measure_eq_lem_828 P Z + (1 - ε * σ) * convex_measure_eq_lem_828 R Z := fun Z hP hR => by
    rw [hY.convex_measure_eq_lem_828 (convex_measure_eq_lem_7078 hP _) (convex_measure_eq_lem_7078 hR _), convex_measure_eq_lem_2292, convex_measure_eq_lem_2292, ht', NNReal.coe_mul]
  have hN : IsZmodLePred2 Y R R = ε * IsZmodLePred2 (θ • P) (σ • R) R := by
    have hsum := convex_measure_eq_lem_674 R (ε * σ) t
    rw [ht, ConvexMeasureNs34.convex_measure_eq_lem_98] at hsum
    rw [convex_measure_eq_lem_2736 hY hsum (h.smul _ _), ← ConvexMeasureNs34.convex_measure_eq_lem_70, ← ConvexMeasureNs34.convex_measure_eq_lem_70, convex_measure_eq_lem_6386]
  have h₁ := convex_measure_le_lem_3242 hM h hle hd hY hQ hPQ val_fld_3994
  have h₂ := convex_measure_le_lem_1664 hR h_step_hyp_18884
  have h₃ : R.S ^ 2 ≤ abelian_heights_eq_lem_3072 R Q ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_3124 hM R hQ.injDef_56) 2
  rw [hQ.eq, convex_measure_eq_lem_4760 hQ.compat, mul_pow, convex_measure_eq_lem_3046 h_step_hyp_18884, hN, ← convex_measure_le_lem_4158] at h₂
  rw [convex_measure_eq_lem_4760 val_fld_3994, ← convex_measure_le_lem_4158] at h₃
  rw [e Y h_step_hyp_31808.symm h_step_hyp_18884.symm, convex_measure_eq_lem_6982 P Y, convex_measure_eq_lem_6982 R Y, e Q hPQ val_fld_3994] at h₂
  rw [convex_measure_eq_lem_6982 Q, convex_measure_eq_lem_6982 Q] at h₁
  rw [e P P.matrix_linear_eq_lem_12230 h.symm, e R h R.matrix_linear_eq_lem_12230, convex_measure_eq_lem_6982 R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem convex_measure_prop_lem_1530 {θ σ : ℚ≥0} (hR : R.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) (sat : IsSaturated P R) (hle : Le ((θ : ℝ≥0) • P) R)
    (hd : ConvexMeasureNs880 P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine convex_measure_prop_lem_264 hle (h.smul _ _) (convex_measure_eq_lem_7078 R.matrix_linear_eq_lem_12230 _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [prime_zmod_exists_lem_2 (p := p)]
  rw [convex_measure_eq_lem_2722, convex_measure_eq_lem_2292, convex_measure_eq_lem_2292, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * convex_measure_eq_lem_828 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * convex_measure_eq_lem_828 P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * convex_measure_eq_lem_828 P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * convex_measure_eq_lem_828 R R - (θ : ℝ≥0) * convex_measure_eq_lem_828 P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * convex_measure_eq_lem_828 R R - (θ : ℝ≥0) * convex_measure_eq_lem_828 P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, val_fld_3994⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := convex_measure_le_lem_574 hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ val_fld_3994
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem convex_measure_exists_lem_438 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) (sat : IsSaturated P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h_step_hyp_27092 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := convex_measure_lt_lem_180 (max_lt h_step_hyp_27092 h2)
  rw [max_lt_iff] at hσ
  have h_le_hyp_11494 : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := convex_measure_lt_lem_180 (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : ConvexMeasureNs880 P R τ σ :=
    (convex_measure_prop_lem_584 hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (convex_measure_prop_lem_1530 hM hR h sat ((convex_measure_eq_lem_1682 P hτ'.le).trans hle (convex_measure_eq_lem_7078 h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [convex_measure_ne_zero_lem_2 h_le_hyp_11494, ConvexMeasureNs34.convex_measure_eq_lem_70] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h_le_hyp_11494)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem convex_measure_prop_of_tendsto_lem_8 (h : ConvexMeasureNs92 P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact Le.convex_measure_prop_of_tendsto_lem_14 (Y := fun _ => R) hle (fun _ _ => P.matrix_linear_eq_lem_12230.smul _ _) (fun _ _ => convex_measure_eq_lem_7078 h _)
    (fun _ _ => R.matrix_linear_eq_lem_12230) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem convex_measure_prop_lem_988 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) (sat : IsSaturated P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → Le (t • P) R → Le (s • P) R := fun hst ht =>
    (convex_measure_eq_lem_1682 P hst).trans ht (convex_measure_eq_lem_7078 h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ Le (t • P) R}
  have supp_coeff_le_of_mvpoly_poly_lem_80 : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, h_abs_le_hyp_170⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ supp_coeff_le_of_mvpoly_poly_lem_80
  have hsup : Le (sSup A • P) R := convex_measure_prop_of_tendsto_lem_8 h hu fun n => (h_abs_le_hyp_170 n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using down h1 hsup
  rw [not_le] at h1
  have h_step_hyp_13372 : θ ≤ sSup A := (min_le_iff.1 (le_csSup supp_coeff_le_of_mvpoly_poly_lem_80 (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', h_step_hyp_27092, hle'⟩ := convex_measure_exists_lem_438 hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup supp_coeff_le_of_mvpoly_poly_lem_80 (hmem hle')) (lt_min h_step_hyp_27092 h1).not_ge

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
