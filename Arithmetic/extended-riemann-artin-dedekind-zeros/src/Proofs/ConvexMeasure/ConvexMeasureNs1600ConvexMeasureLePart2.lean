module

public import Proofs.ConvexMeasure.ConvexMeasureNs1600Measurable14Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
section h_step_hyp_26744
variable {p : ℕ} [Fact p.Prime]
theorem convex_measure_le_lem_748 {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ ConvexMeasureNs884.logPrimeDef_8 p t μ ∧ ConvexMeasureNs884.logPrimeDef_8 p t μ < p * t := by
  have hq : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_intCast, e] at h₁
  rw [Real.rpow_intCast, Real.rpow_add_one (by linarith), e] at h₂
  simp only [ConvexMeasureNs884.logPrimeDef_8, ht.ne', ↓reduceIte]
  have h₃ : μ * ((t / μ) * p) = p * t := by field_simp
  exact ⟨(div_le_iff₀' hμ).1 h₁, by nlinarith⟩
theorem convex_measure_eq_lem_3260 (γ : ConvexMeasureNs884 (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.primePrimeDef_2.1 μ : ℝ) = ConvexMeasureNs884.logPrimeDef_8 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  unfold ConvexMeasureNs884.logPrimeDef_8; split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [hμ.1]) (zpow_nonneg (Nat.cast_nonneg _) _)]
theorem convex_measure_eq_lem_6972 (γ : ConvexMeasureNs884 (p := p)) : IsZmodExistsPred γ.primePrimeDef_2 := fun μ hμ => by
  have h := convex_measure_eq_lem_3260 γ hμ
  unfold ConvexMeasureNs884.logPrimeDef_8 at h; split_ifs at h
  exacts [.inl (by exact_mod_cast h), .inr ⟨_, h⟩]
theorem convex_measure_le_lem_1916 (γ : ConvexMeasureNs884 (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.primePrimeDef_2.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.primePrimeDef_2.1 μ := by
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, card_eq_lem, NNReal.coe_mul, NNReal.coe_mul,
    convex_measure_eq_lem_3260 γ hμ, NNReal.coe_natCast]
  rcases (γ.1 μ).coe_nonneg.eq_or_lt with h0 | h0
  · simp [← h0, ConvexMeasureNs884.logPrimeDef_8]
  · have h := convex_measure_le_lem_748 (p := p) h0 (one_pos.trans_le hμ.1)
    exact ⟨by linarith, mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg p)⟩
end h_step_hyp_26744
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} {B : ConvexMeasureNs1978 X}
theorem convex_measure_prop_lem_164 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p B.m l) : ∀ᵐ μ ∂B.m,
    (ConvexMeasureNs884.const (p := p) l).primePrimeDef_2.1 μ < ((ConvexMeasureNs884.const (p := p) l).smul p).1 μ ∧
      ((ConvexMeasureNs884.const (p := p) l).smul p).1 μ < p * (ConvexMeasureNs884.const (p := p) l).primePrimeDef_2.1 μ := by
  filter_upwards [convex_measure_mem_lem_466 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ coeff_ne_zero_of_val_lem
  have h := convex_measure_le_lem_748 (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have hne' : ConvexMeasureNs884.logPrimeDef_8 p l μ ≠ l := coeff_ne_zero_of_val_lem
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, card_eq_lem, NNReal.coe_mul, NNReal.coe_mul,
    convex_measure_eq_lem_3260 _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne'.symm)
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)⟩
def zmodZmodDef_10 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.convexMeasureDef_370 (zmodZmodDef_80 s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_7250 (W : ConvexMeasureNs34 a) (s) : tensorLiouvilleDef_126 (zmodZmodDef_10 a z₀ s) (W.F (absZmodDef_34 s)) = tensorLiouvilleDef_126 z₀ (W.f 0) ∧
    tensorLiouvilleDef_126 (zmodZmodDef_10 a z₀ s) (W.F (coreArithmeticDef_1870 s)) = tensorLiouvilleDef_126 z₀ (W.f 1) ∧
      tensorLiouvilleDef_126 (zmodZmodDef_10 a z₀ s) (W.H (absZmodDef_42 s)) = tensorLiouvilleDef_126 z₀ (W.h 1) := by
  have hF : ∀ i, W.F ((zmodZmodDef_80 s).1 (e p i)) = a.convexMeasureDef_370 (zmodZmodDef_80 s) (W.f i) := fun i =>
    (W.prop_fld_178 _ _ (matrix_linear_ne_zero_lem i)).symm
  have hH : W.H (absZmodDef_42 s) = a.convexMeasureDef_370 (zmodZmodDef_80 s) (W.h 1) := by
    rw [W.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 1), ← submodule_zmod_eq_lem_6 s]
  simp only [zmodZmodDef_10, ← zmod_eq_lem_1164 s, ← zmod_eq_lem_48 s, hF, hH, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_2520, and_self]
def ConvexMeasureNs2 (B : ConvexMeasureNs1978 X) (z₀ : M.F) : Prop :=
  ∀ δ, tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 δ).f 1) = 0 ∧ tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 δ).h 1) = 0
theorem ConvexMeasureNs2.IsConvexMeasureExistsPred58 (h : ConvexMeasureNs2 B z₀) : ConvexMeasureNs544 B (zmodZmodDef_10 a z₀) := fun δ s =>
  ⟨(convex_measure_eq_lem_7250 _ s).2.1.trans (h δ).1, (convex_measure_eq_lem_7250 _ s).2.2.trans (h δ).2⟩
theorem ConvexMeasureNs2.convex_measure_eq_lem_410 (h : ConvexMeasureNs2 B z₀) (c ψ) : zmodDef_58 (zmodZmodDef_10 a z₀) c (MatrixLinearStateNs.init (abs_mem_lem_266 B)) ψ =
    (p + 1) * (tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 ψ).f 0) - convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 ψ) (B.convex_measure_ne_zero_lem_166 c)) := by
  have hs : ∀ s, tensorLiouvilleDef_126 ((MatrixLinearStateNs.init (abs_mem_lem_266 B)).d.convexMeasureDef_370 (zmodZmodDef_10 a z₀ s))
      ((MatrixLinearStateNs.init (abs_mem_lem_266 B)).d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) = tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 ψ).f 0) := fun s =>
    (h.IsConvexMeasureExistsPred58.convex_measure_eq_lem_4278 _ ψ s).trans (convex_measure_eq_lem_7250 _ s).1
  rw [zmodDef_58, cardSumZmodDef, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_zmod_eq_lem_24, mul_sub]
theorem convex_measure_eq_lem_264 (c) : convexMeasureDef_660 B (zmodZmodDef_10 a z₀) c =
    ((p + 1) ^ 2 * norm_integral_eq_of_measurable_lem z₀ ^ 2 - zmodDef_400 (zmodZmodDef_10 a z₀) ^ 2) / 2 - p * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 c).f 0) ^ 2 := by
  rw [convexMeasureDef_660, Finset.sum_congr rfl fun s _ => by rw [zmodZmodDef_10, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_3402], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_zmod_eq_lem_24]
  ring
variable [IsAlgClosed K] (hM : M.mass_2 = 1) (h : ConvexMeasureNs2 B z₀)
include hM h
theorem ConvexMeasureNs2.convex_measure_le_lem_1978 (γ : ConvexMeasureNs884 (p := p)) : p * ((p + 1) * (tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 γ).f 0) -
    convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2))) ≤ convexMeasureDef_660 B (zmodZmodDef_10 a z₀) γ.primePrimeDef_2 := by
  have hb := convex_measure_prop_lem_1126 hM h.IsConvexMeasureExistsPred58 (convex_measure_eq_lem_6972 γ) (ψ := γ.smul p) (fun μ hμ => convex_measure_le_lem_1916 γ μ hμ)
    (MatrixLinearStateNs.init (abs_mem_lem_266 B))
  rwa [convex_measure_eq_lem_6742, h.convex_measure_eq_lem_410, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p B.m l) {E : ℝ}
  (hE : E ≤ tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 (.const l)).f 0) - convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 (.const l)) (B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2))
  (hcap : convexMeasureDef_660 B (zmodZmodDef_10 a z₀) (ConvexMeasureNs884.const l).primePrimeDef_2 ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem ConvexMeasureNs2.sum_ne_zero_of_abs_lem {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε < p * l ∧ ∀ ψ : ConvexMeasureNs884 (p := p),
    (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ ε) → ConvexMeasureNs48 B (zmodZmodDef_10 a z₀) (ConvexMeasureNs884.const l).primePrimeDef_2 ψ
      (p * ((p + 1) * E) + η * ε) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := convex_measure_prop_lem_1024 hM h.IsConvexMeasureExistsPred58 (convex_measure_eq_lem_6972 _) (h_eq_hyp_6376 := (ConvexMeasureNs884.const l).smul p)
    (fun μ hμ => convex_measure_le_lem_1916 _ μ hμ) (convex_measure_prop_lem_164 hl) hη
  obtain ⟨ε, hε, hε₀⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and (Ioo_mem_nhdsGT (show (0 : ℝ) < p * l by
    have := (Fact.out : p.Prime).pos; have := hl.1; positivity))).exists
  exact ⟨ε, hε₀.1, hε₀.2, fun ψ hψ σ => ((hε ψ fun μ hμ => by
    rw [card_eq_lem, NNReal.coe_mul, NNReal.coe_natCast]; exact hψ μ hμ) σ).trans (by linarith)⟩
private theorem ConvexMeasureNs2.polynomial_rings_eq_zero_lem_8 : E = 0 := by
  by_contra h_step_hyp_4904
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := hl.1
  have hA : 0 < (p + 1) * |E| := by have := abs_pos.2 h_step_hyp_4904; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.sum_ne_zero_of_abs_lem hM hl hcap (η := (p + 1) * |E| / (2 * l)) (by positivity)
  set τ : ℝ≥0 := ⟨ε / l, by positivity⟩
  have hτ : (τ : ℝ) * l = ε := div_mul_cancel₀ _ h_ne_zero_hyp_608.ne'
  have h_step_hyp_34902 : τ ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact (div_le_iff₀ h_ne_zero_hyp_608).2 hεp.le
  have key : ∀ s : ℝ≥0, |(s : ℝ) - p| ≤ τ →
      s * ((p + 1) * E) ≤ p * ((p + 1) * E) + (p + 1) * |E| * τ / 2 :=
    fun s hs => by
    have h₁ := hb ((ConvexMeasureNs884.const l).smul s) (fun μ _ => by
      simp only [card_eq_lem, NNReal.coe_mul]
      change |(s : ℝ) * l - p * l| ≤ ε
      rw [← hτ, show (s : ℝ) * l - p * l = (s - p) * l by ring, abs_mul, abs_of_pos h_ne_zero_hyp_608]
      exact mul_le_mul_of_nonneg_right hs h_ne_zero_hyp_608.le) (MatrixLinearStateNs.init (abs_mem_lem_266 B))
    rw [convex_measure_eq_lem_6742, h.convex_measure_eq_lem_410, ← hτ] at h₁
    have e : (p + 1) * |E| / (2 * l) * (τ * l) = (p + 1) * |E| * τ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
      s.coe_nonneg]
  have h₁ := key (p + τ) (by simp)
  have h₂ := key (p - τ) (by rw [NNReal.coe_sub h_step_hyp_34902]; simp)
  rw [NNReal.coe_sub h_step_hyp_34902] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_pos hA (show (0 : ℝ) < τ from div_pos hε h_ne_zero_hyp_608)
  rcases abs_cases E with ⟨h_exp_le_hyp_114, -⟩ | ⟨h_exp_le_hyp_114, -⟩ <;> rw [h_exp_le_hyp_114] at h₁ h₂ h₃ <;> nlinarith
theorem ConvexMeasureNs2.convex_measure_le_lem_44 : E ≤ 0 := (h.polynomial_rings_eq_zero_lem_8 hM hl hE hcap).le
theorem ConvexMeasureNs2.convex_measure_le_lem_2372 :
    0 ≤ zmodDef_58 (zmodZmodDef_10 a z₀) (ConvexMeasureNs884.const l).primePrimeDef_2 (MatrixLinearStateNs.init (abs_mem_lem_266 B)) (ConvexMeasureNs884.const l).primePrimeDef_2 := by
  set c := (ConvexMeasureNs884.const (p := p) l).primePrimeDef_2
  set N := zmodDef_58 (zmodZmodDef_10 a z₀) c (MatrixLinearStateNs.init (abs_mem_lem_266 B)) c
  by_contra! hN
  have matrix_linear_eq_lem_8968 : (0 : ℝ) < p * l := by have := (Fact.out : p.Prime).pos; have := hl.1; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.sum_ne_zero_of_abs_lem hM hl hcap (η := -N / (2 * (p * l)))
    (by have := neg_pos.2 hN; positivity)
  set τ : ℝ≥0 := ⟨ε / (p * l), by positivity⟩
  have hτ : (τ : ℝ) * (p * l) = ε := div_mul_cancel₀ _ matrix_linear_eq_lem_8968.ne'
  have hcle : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ : ℝ) ≤ p * l := fun μ hμ => by
    have h₁ := NNReal.coe_le_coe.2 (convex_measure_le_lem_1916 (ConvexMeasureNs884.const l) μ hμ).1
    rwa [card_eq_lem, NNReal.coe_mul, NNReal.coe_natCast] at h₁
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul τ).1 μ ≤ ((ConvexMeasureNs884.const (p := p) l).smul p).1 μ :=
    fun μ hμ => by
    have h₁ : (τ : ℝ) * c.1 μ ≤ p * l := by
      nlinarith [mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg]
    rwa [← NNReal.coe_le_coe, card_eq_lem, card_eq_lem, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
  have hs := convex_measure_prop_lem_522 B (h_eq_hyp_6376 := ((ConvexMeasureNs884.const l).smul p).convexMeasureDef_20 (c.smul τ)) (ψ₁ := c.smul τ)
    (ψ := (ConvexMeasureNs884.const l).smul p) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm
  have h₁ := (hb (((ConvexMeasureNs884.const l).smul p).convexMeasureDef_20 (c.smul τ)) fun μ hμ => by
    rw [convex_measure_eq_lem_104, NNReal.coe_sub (hle μ hμ), card_eq_lem, card_eq_lem, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change |(p : ℝ) * l - τ * c.1 μ - p * l| ≤ ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), ← hτ]
    exact mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg).core_arithmetic_le_lem_86 hs
    (MatrixLinearStateNs.init (abs_mem_lem_266 B))
  rw [convex_measure_eq_lem_6742, convex_measure_eq_lem_6742, h.convex_measure_eq_lem_410 c (ConvexMeasureNs884.const l), NNReal.coe_natCast, ← hτ] at h₁
  change _ ≤ _ + _ + τ * N at h₁
  have e : -N / (2 * (p * l)) * (τ * (p * l)) = -N * τ / 2 := by
    rw [div_mul_eq_mul_div, show -N * (τ * (p * l)) = -N * τ * (p * l) by ring,
      mul_div_mul_right _ _ matrix_linear_eq_lem_8968.ne']
  nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
    (Nat.cast_nonneg (α := ℝ) p), mul_pos (neg_pos.2 hN) (show (0 : ℝ) < τ from div_pos hε matrix_linear_eq_lem_8968)]
theorem ConvexMeasureNs2.convex_measure_eq_zero_lem_638 : norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 0) ^ 2 ≤
    tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 0) ∧ E = 0 := by
  have hN := h.convex_measure_le_lem_2372 hM hl hE hcap
  rw [h.convex_measure_eq_lem_410, convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266] at hN
  exact ⟨by nlinarith [show (0 : ℝ) < p + 1 by positivity], h.polynomial_rings_eq_zero_lem_8 hM hl hE hcap⟩
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
