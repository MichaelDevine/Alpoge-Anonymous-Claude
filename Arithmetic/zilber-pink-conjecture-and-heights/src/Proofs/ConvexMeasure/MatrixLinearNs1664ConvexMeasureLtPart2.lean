module

public import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureNs1108Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {G P Q R Y : ConvexMeasureNs34 a}
theorem convex_measure_lt_lem_180 {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans h₁.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  refine ⟨q.toNNRat, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, e] <;> assumption
def ConvexMeasureNs880 (P R : ConvexMeasureNs34 a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : ConvexMeasureNs34 a) (c : ℝ≥0), Le G (c • R) → ConvexMeasureNs92 P G → θ * convex_measure_eq_lem_828 P G ≤ σ * convex_measure_eq_lem_828 R G
theorem ConvexMeasureNs880.mono {θ σ θ' σ' : ℝ≥0} (h : ConvexMeasureNs880 P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') :
    ConvexMeasureNs880 P R θ' σ' := by
  intro G c hG hPG
  nlinarith [h G c hG hPG, hPG.convex_measure_le_lem_910, (convex_measure_eq_zero_lem_752 hG).symm.convex_measure_le_lem_910,
    NNReal.coe_le_coe.2 hθ, NNReal.coe_le_coe.2 hσ]
def IsSaturated (P R : ConvexMeasureNs34 a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : ConvexMeasureNs34 a,
    ConvexMeasureNs1172 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ ConvexMeasureNs2172 Y Q ∧ ConvexMeasureNs92 P Q ∧ ConvexMeasureNs92 R Q
variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM
theorem convex_measure_prop_lem_584 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : ConvexMeasureNs880 P R θ σ := by
  intro G c hG hPG
  have h_eq_hyp_8782 := (convex_measure_eq_zero_lem_752 hG).symm
  have ha := convex_measure_le_lem_1626 hM hR hP h hG
  have hT := convex_measure_le_lem_1332 (A := (θ * 2) • P) (B := (2 : ℝ≥0) • R) (C := (θ * ((p : ℝ≥0) + 1)) • R)
    (h.smul _ _) (R.matrix_linear_eq_lem_12230.smul _ _) (h.smul _ _) G
  have e : IsZmodLePred2 (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * IsZmodLePred2 (θ • P) R G := by
    rw [ConvexMeasureNs34.convex_measure_eq_lem_70, mul_comm, ← ConvexMeasureNs34.convex_measure_eq_lem_70, convex_measure_eq_lem_6386]; norm_num
  rw [← ConvexMeasureNs34.convex_measure_eq_lem_70 θ, ← ConvexMeasureNs34.convex_measure_eq_lem_70 θ, convex_measure_eq_lem_6386, e, convex_measure_eq_lem_2722 (θ • P),
    convex_measure_eq_lem_5312 hle (convex_measure_eq_lem_7078 hPG θ) h_eq_hyp_8782, convex_measure_eq_lem_2292,
    ConvexMeasureNs34.convex_measure_eq_lem_70 θ, abs_le_lem_418 h_eq_hyp_8782] at hT
  have h_le_hyp_14838 : (θ : ℝ) ≤ σ := h₁
  have h2 : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_14838 h_eq_hyp_8782.convex_measure_le_lem_910, hPG.convex_measure_le_lem_910]
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h2 h_eq_hyp_8782.convex_measure_le_lem_910, hPG.convex_measure_le_lem_910]
theorem convex_measure_le_lem_3242 {ε θ σ t : ℝ≥0} (h : ConvexMeasureNs92 P R) (hle : Le (θ • P) R) (hd : ConvexMeasureNs880 P R θ σ)
    (hY : ConvexMeasureNs1172 ((ε * θ) • P) (t • R) Y) (hQ : ConvexMeasureNs2172 Y Q) (hPQ : ConvexMeasureNs92 P Q) (val_fld_3994 : ConvexMeasureNs92 R Q) :
    θ * (convex_measure_eq_lem_828 Q P - convex_measure_eq_lem_828 Y P) ≤ σ * (convex_measure_eq_lem_828 Q R - convex_measure_eq_lem_828 Y R) := by
  have h_step_hyp_18884 := core_arithmetic_le_lem_86 hY (convex_measure_eq_lem_674 R ε t) (by rw [← ConvexMeasureNs34.convex_measure_eq_lem_70]; exact hle.smul ε)
  have h_step_hyp_31808 := hY.convex_measure_eq_lem_100 (convex_measure_eq_lem_7078 P.matrix_linear_eq_lem_12230 _) (convex_measure_eq_lem_7078 h.symm _)
  have h_eq_hyp_3048 := convex_measure_eq_zero_lem_752 h_step_hyp_18884
  obtain ⟨⟨G, hG⟩, h_step_hyp_59902⟩ := ConvexMeasureNs2172.le hM hQ
  have h_step_hyp_61504 := hG.convex_measure_eq_lem_5748 h_eq_hyp_3048 val_fld_3994.symm
  have h_eq_hyp_2758 := hG.convex_measure_eq_lem_5748 h_step_hyp_31808 hPQ.symm
  have h_cont_hyp_150 : Le G (((p : ℝ≥0) * (ε + t)) • R) := by
    rw [← ConvexMeasureNs34.convex_measure_eq_lem_70]
    exact ((zmod_eq_lem_178 hG.symm).trans h_step_hyp_59902 (convex_measure_eq_lem_284 hG.1.symm _)).trans (h_step_hyp_18884.smul _)
      (convex_measure_eq_lem_284 (convex_measure_eq_lem_284 h_step_hyp_61504 _) _)
  have hD := hd G _ h_cont_hyp_150 h_eq_hyp_2758.symm
  rw [hG.convex_measure_eq_lem_828 h_step_hyp_31808 h_eq_hyp_2758, hG.convex_measure_eq_lem_828 h_eq_hyp_3048 h_step_hyp_61504, convex_measure_eq_lem_6982 G P, convex_measure_eq_lem_6982 G R]
  simpa using hD
theorem convex_measure_le_lem_574 {ε θ σ t : ℝ≥0} (hR : R.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) (hle : Le (θ • P) R)
    (hd : ConvexMeasureNs880 P R θ σ) (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : ConvexMeasureNs1172 ((ε * θ) • P) (t • R) Y)
    (hQ : ConvexMeasureNs2172 Y Q) (hPQ : ConvexMeasureNs92 P Q) (val_fld_3994 : ConvexMeasureNs92 R Q) :
    2 * (p - 1) * IsZmodLePred2 (θ • P) (σ • R) R ≤ (p - 1) * (σ * convex_measure_eq_lem_828 R R - θ * convex_measure_eq_lem_828 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * convex_measure_eq_lem_828 R R - 2 * σ * θ * convex_measure_eq_lem_828 P R + θ ^ 2 * convex_measure_eq_lem_828 P P)) := by
  have h_eq_hyp_3504 := convex_measure_eq_lem_7078 h (ε * θ)
  have h_eq_hyp_2588 := convex_measure_eq_lem_7078 R.matrix_linear_eq_lem_12230 t
  have hPP' := convex_measure_eq_lem_7078 P.matrix_linear_eq_lem_12230 (ε * θ)
  have h_norm_lt_hyp_40 := convex_measure_eq_lem_7078 h.symm t
  have h_step_hyp_18884 := hY.convex_measure_eq_lem_100 h_eq_hyp_3504 h_eq_hyp_2588
  have h_step_hyp_31808 := hY.convex_measure_eq_lem_100 hPP' h_norm_lt_hyp_40
  have iR := hY.convex_measure_eq_lem_828 h_eq_hyp_3504 h_eq_hyp_2588
  have val_fld_2604 := hY.convex_measure_eq_lem_828 hPP' h_norm_lt_hyp_40
  have mvpolyPolyLogDef_4 := hY.convex_measure_eq_lem_828 (convex_measure_eq_lem_7078 hPQ _) (convex_measure_eq_lem_7078 val_fld_3994 _)
  have iY := hY.convex_measure_eq_lem_828 (convex_measure_eq_lem_7078 h_step_hyp_31808.symm _) (convex_measure_eq_lem_7078 h_step_hyp_18884.symm _)
  simp only [convex_measure_eq_lem_2292] at iR val_fld_2604 mvpolyPolyLogDef_4 iY
  rw [convex_measure_eq_lem_6982 R P] at val_fld_2604
  rw [convex_measure_eq_lem_6982 P Q, convex_measure_eq_lem_6982 R Q] at mvpolyPolyLogDef_4
  rw [convex_measure_eq_lem_6982 P Y, val_fld_2604, convex_measure_eq_lem_6982 R Y, iR] at iY
  have hD := convex_measure_le_lem_3242 hM h hle hd hY hQ hPQ val_fld_3994
  have hb := convex_measure_le_lem_1664 hR h_step_hyp_18884
  rw [mul_pow, convex_measure_eq_lem_3046 h_step_hyp_18884, hQ.eq, convex_measure_eq_lem_4760 hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ abelian_heights_eq_lem_3072 R Q ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_3124 hM R hQ.injDef_56) 2
  rw [convex_measure_eq_lem_4760 val_fld_3994, convex_measure_eq_lem_6982 R Q] at hRS
  simp only [← convex_measure_le_lem_4158] at hb hRS
  have h_supp_coeff_le_hyp : ConvexMeasureNs1172 ((ε * σ) • R) (t • R) R := by
    simpa only [ht, ConvexMeasureNs34.convex_measure_eq_lem_98] using convex_measure_eq_lem_674 R (ε * σ) t
  have hN : IsZmodLePred2 Y R R = ε * IsZmodLePred2 (θ • P) (σ • R) R := by
    rw [convex_measure_eq_lem_2736 hY h_supp_coeff_le_hyp (h.smul _ _), ← ConvexMeasureNs34.convex_measure_eq_lem_70, ← ConvexMeasureNs34.convex_measure_eq_lem_70, convex_measure_eq_lem_6386]
  rw [hN] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := by rw [← NNReal.coe_one, ← ht]; push_cast; ring
  push_cast at iR val_fld_2604 mvpolyPolyLogDef_4 iY hD hb
  rw [ht'] at iR val_fld_2604 mvpolyPolyLogDef_4 iY
  rw [iR, val_fld_2604] at hD
  rw [iR, mvpolyPolyLogDef_4, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
theorem convex_measure_prop_lem_1530 {θ σ : ℚ≥0} (hR : R.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) (sat : IsSaturated P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : ConvexMeasureNs880 P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  set C : ℝ := (2 + (p + 1) / 2) * ((σ : ℝ≥0) ^ 2 * convex_measure_eq_lem_828 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * convex_measure_eq_lem_828 P R +
    (θ : ℝ≥0) ^ 2 * convex_measure_eq_lem_828 P P)
  have key : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → 2 * (p - 1) * IsZmodLePred2 ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * convex_measure_eq_lem_828 R R - (θ : ℝ≥0) * convex_measure_eq_lem_828 P R) + (ε : ℝ≥0) * C := by
    intro ε hε h_le_hyp_14060
    obtain ⟨Y, Q, hY, hQ, hPQ, val_fld_3994⟩ := sat (ε * θ) (1 - ε * σ)
    rw [NNRat.cast_mul] at hY
    refine convex_measure_le_lem_574 hM hR h hle hd (by exact_mod_cast hε) ?_ hY hQ hPQ val_fld_3994
    rw [← NNRat.cast_mul, ← NNRat.cast_add, add_tsub_cancel_of_le h_le_hyp_14060, NNRat.cast_one]
  have hp : (1 : ℝ) ≤ p - 1 := by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le]
  have hlim : 2 * (p - 1) * IsZmodLePred2 ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * convex_measure_eq_lem_828 R R - (θ : ℝ≥0) * convex_measure_eq_lem_828 P R) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (σ : ℝ) (|C| / δ))
    have h_step_hyp_12912 : (σ : ℝ) < n := (le_max_left _ _).trans_lt hn
    have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := (σ.cast_nonneg).trans_lt h_step_hyp_12912
    have hk := key (1 / n) (one_div_pos.2 (by exact_mod_cast core_arithmetic_le_lem_1142)) (by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast core_arithmetic_le_lem_1142), mul_one]; exact_mod_cast h_step_hyp_12912.le)
    have h_le_hyp_2696 : (((1 / n : ℚ≥0) : ℝ≥0) : ℝ) * C ≤ |C| / n := by
      push_cast; rw [one_div_mul_eq_div]; gcongr; exact le_abs_self C
    have h3 : |C| / n < δ := by
      rw [div_lt_iff₀ core_arithmetic_le_lem_1142]; linarith [(div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)]
    linarith
  refine convex_measure_prop_lem_264 hle (h.smul _ _) (convex_measure_eq_lem_7078 R.matrix_linear_eq_lem_12230 _) ?_
  rw [convex_measure_eq_lem_2722, convex_measure_eq_lem_2292, convex_measure_eq_lem_2292]
  nlinarith
theorem convex_measure_exists_lem_438 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) (sat : IsSaturated P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h_step_hyp_27092 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h2 : 2 - p * θ < 1 := by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]; exact add_lt_add_right hθ 1
    · rw [tsub_eq_zero_of_le h']; exact zero_lt_one
  obtain ⟨σ, h_step_hyp_15786, h_lt_hyp_2044⟩ := convex_measure_lt_lem_180 (max_lt h_step_hyp_27092 h2)
  have h_ne_zero_hyp_2022 : 0 < θ := pos_of_ne_zero fun h0 => by simp [h0] at hθ
  obtain ⟨τ, hτ₁, hτ₂⟩ := convex_measure_lt_lem_180 (mul_lt_of_lt_one_left h_ne_zero_hyp_2022 h_lt_hyp_2044 : (σ : ℝ≥0) * θ < θ)
  have h_le_hyp_14838 : θ ≤ σ := (le_max_left _ _).trans h_step_hyp_15786.le
  have hd := (convex_measure_prop_lem_584 hM hR hP h hle h_le_hyp_14838
    (tsub_le_iff_right.1 ((le_max_right _ _).trans h_step_hyp_15786.le))).mono hτ₂.le le_rfl
  have h_step_hyp_54162 := convex_measure_prop_lem_1530 hM hR h sat ((convex_measure_eq_lem_1682 P hτ₂.le).trans hle (convex_measure_eq_lem_7078 h _)) hd
  have h_le_hyp_11494 : (σ : ℝ≥0) ≠ 0 := (h_ne_zero_hyp_2022.trans_le h_le_hyp_14838).ne'
  refine ⟨(σ : ℝ≥0)⁻¹ * τ, ?_, ?_⟩
  · rwa [gt_iff_lt, lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h_le_hyp_11494)]
  · simpa only [ConvexMeasureNs34.convex_measure_eq_lem_70, convex_measure_ne_zero_lem_2 h_le_hyp_11494] using h_step_hyp_54162.smul (σ : ℝ≥0)⁻¹
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem convex_measure_prop_of_tendsto_lem_8 (h : ConvexMeasureNs92 P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R :=
  Le.convex_measure_prop_of_tendsto_lem_14 hle (fun _ _ => P.matrix_linear_eq_lem_12230.smul _ _) (fun _ _ => convex_measure_eq_lem_7078 h _)
    (fun _ _ => R.matrix_linear_eq_lem_12230)
    ⟨(CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (θ, P.f 0)).comp (hu.prodMk_nhds tendsto_const_nhds),
      (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (θ, P.h 0)).comp (hu.prodMk_nhds tendsto_const_nhds)⟩
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem convex_measure_prop_lem_988 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) (sat : IsSaturated P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using convex_measure_eq_lem_1682 P h1 : Le P (θ • P)).trans hle h
  set S : Set ℝ≥0 := {x | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx =>
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n => (hu n).2.1,
      convex_measure_prop_of_tendsto_lem_8 h hx fun n => (hu n).2.2⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  obtain ⟨hT₁, hT₂, hT₃⟩ := hS.csSup_mem ⟨θ, le_rfl, h1.le, hle⟩ hbdd
  rcases hT₂.lt_or_eq with hT | hT
  · obtain ⟨θ', h_step_hyp_27092, hle'⟩ := convex_measure_exists_lem_438 hM hR hP h sat (hθ.trans_le (by gcongr)) hT hT₃
    exact absurd (le_csSup hbdd ⟨le_min (hT₁.trans h_step_hyp_27092.le) h1.le, min_le_right _ _,
      (convex_measure_eq_lem_1682 P (min_le_left _ _)).trans hle' (convex_measure_eq_lem_7078 h _)⟩) (lt_min h_step_hyp_27092 hT).not_ge
  · simpa only [hT, ConvexMeasureNs34.convex_measure_eq_lem_98] using hT₃

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
