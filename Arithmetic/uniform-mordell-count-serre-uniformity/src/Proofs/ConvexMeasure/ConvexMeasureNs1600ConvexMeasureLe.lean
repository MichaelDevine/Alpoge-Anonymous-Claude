module

public import Proofs.ConvexMeasure.ConvexMeasureNs1600Measurable14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34

section h_step_hyp_26744
variable {p : ℕ} [Fact p.Prime]
theorem convex_measure_le_lem_748 {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ ConvexMeasureNs884.logPrimeDef_8 p t μ ∧ ConvexMeasureNs884.logPrimeDef_8 p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [ConvexMeasureNs884.logPrimeDef_8, ite_eq_right ht.ne']
  constructor <;> linarith
theorem convex_measure_eq_lem_3260 (γ : ConvexMeasureNs884 (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.primePrimeDef_2.1 μ : ℝ) = ConvexMeasureNs884.logPrimeDef_8 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [ConvexMeasureNs884.logPrimeDef_8]
  split_ifs <;> positivity
theorem convex_measure_eq_lem_6972 (γ : ConvexMeasureNs884 (p := p)) : IsZmodExistsPred γ.primePrimeDef_2 := fun μ hμ => by
  have h := convex_measure_eq_lem_3260 γ hμ
  rw [ConvexMeasureNs884.logPrimeDef_8] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem convex_measure_le_lem_1916 (γ : ConvexMeasureNs884 (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.primePrimeDef_2.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.primePrimeDef_2.1 μ := by
  rw [card_eq_lem]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.primePrimeDef_2.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [convex_measure_eq_lem_3260 γ hμ, h, ConvexMeasureNs884.logPrimeDef_8]; simp)
    simp [h, h₀]
  · have h₁ := convex_measure_le_lem_748 (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← convex_measure_eq_lem_3260 γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end h_step_hyp_26744

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} {B : ConvexMeasureNs1978 X}
theorem convex_measure_prop_lem_164 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p B.m l) : ∀ᵐ μ ∂B.m,
    (ConvexMeasureNs884.const (p := p) l).primePrimeDef_2.1 μ < ((ConvexMeasureNs884.const (p := p) l).smul p).1 μ ∧
      ((ConvexMeasureNs884.const (p := p) l).smul p).1 μ < p * (ConvexMeasureNs884.const (p := p) l).primePrimeDef_2.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [convex_measure_mem_lem_466 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ coeff_ne_zero_of_val_lem
  have h₁ := convex_measure_le_lem_748 (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := convex_measure_eq_lem_3260 (ConvexMeasureNs884.const (p := p) l) hμ
  change _ = ConvexMeasureNs884.logPrimeDef_8 p l μ at h₂
  have h₃ : (l : ℝ) < (ConvexMeasureNs884.const (p := p) l).primePrimeDef_2.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm coeff_ne_zero_of_val_lem)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def zmodZmodDef_10 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.convexMeasureDef_370 (zmodZmodDef_80 s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_7250 (W : ConvexMeasureNs34 a) (s) : tensorLiouvilleDef_126 (zmodZmodDef_10 a z₀ s) (W.F (absZmodDef_34 s)) = tensorLiouvilleDef_126 z₀ (W.f 0) ∧
    tensorLiouvilleDef_126 (zmodZmodDef_10 a z₀ s) (W.F (coreArithmeticDef_1870 s)) = tensorLiouvilleDef_126 z₀ (W.f 1) ∧ tensorLiouvilleDef_126 (zmodZmodDef_10 a z₀ s) (W.H (absZmodDef_42 s)) = tensorLiouvilleDef_126 z₀ (W.h 1) := by
  rw [← zmod_eq_lem_1164, ← zmod_eq_lem_48, ← submodule_zmod_eq_lem_6, ← W.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), ← W.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 1),
    ← W.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 1)]
  exact ⟨convex_measure_eq_lem_2520 _ _ _ _, convex_measure_eq_lem_2520 _ _ _ _, convex_measure_eq_lem_2520 _ _ _ _⟩
def ConvexMeasureNs2 (B : ConvexMeasureNs1978 X) (z₀ : M.F) : Prop := ∀ δ, tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 δ).f 1) = 0 ∧ tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 δ).h 1) = 0
theorem ConvexMeasureNs2.IsConvexMeasureExistsPred58 (h : ConvexMeasureNs2 B z₀) : ConvexMeasureNs544 B (zmodZmodDef_10 a z₀) := fun δ s =>
  ⟨(convex_measure_eq_lem_7250 _ s).2.1.trans (h δ).1, (convex_measure_eq_lem_7250 _ s).2.2.trans (h δ).2⟩
theorem ConvexMeasureNs2.convex_measure_eq_lem_410 (h : ConvexMeasureNs2 B z₀) (c ψ) : zmodDef_58 (zmodZmodDef_10 a z₀) c (MatrixLinearStateNs.init (abs_mem_lem_266 B)) ψ =
    (p + 1) * (tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 ψ).f 0) - convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 ψ) (B.convex_measure_ne_zero_lem_166 c)) := by
  have h₁ := fun s => h.IsConvexMeasureExistsPred58.convex_measure_eq_lem_4278 (MatrixLinearStateNs.init (abs_mem_lem_266 B)) ψ s
  have h₂ : ∀ s, tensorLiouvilleDef_126 ((MatrixLinearStateNs.init (abs_mem_lem_266 B)).d.convexMeasureDef_370 (zmodZmodDef_10 a z₀ s))
      ((MatrixLinearStateNs.init (abs_mem_lem_266 B)).d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).F (absZmodDef_34 s))) = tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 ψ).f 0) := fun s => by
    rw [MatrixLinearStateNs.matrix_linear_mem_lem_844, MatrixLinearStateNs.matrix_linear_mem_lem_844]
    exact (convex_measure_eq_lem_7250 (B.convex_measure_ne_zero_lem_166 ψ) s).1
  rw [zmodDef_58, cardSumZmodDef, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_zmod_eq_lem_24, mul_sub]
theorem convex_measure_eq_lem_264 (c) : convexMeasureDef_660 B (zmodZmodDef_10 a z₀) c =
    ((p + 1) ^ 2 * norm_integral_eq_of_measurable_lem z₀ ^ 2 - zmodDef_400 (zmodZmodDef_10 a z₀) ^ 2) / 2 - p * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 c).f 0) ^ 2 := by
  have h : ∀ s, norm_integral_eq_of_measurable_lem (zmodZmodDef_10 a z₀ s) = norm_integral_eq_of_measurable_lem z₀ := fun s => convex_measure_eq_lem_3402 _ (a.matrixLinearDef_900 _ Unit) _
  simp only [convexMeasureDef_660, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_zmod_eq_lem_24]
  ring

variable [IsAlgClosed K] (hM : M.mass_2 = 1) (h : ConvexMeasureNs2 B z₀)
include hM h
theorem ConvexMeasureNs2.convex_measure_le_lem_1978 (γ : ConvexMeasureNs884 (p := p)) :
    p * ((p + 1) * (tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 γ).f 0) - convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2))) ≤ convexMeasureDef_660 B (zmodZmodDef_10 a z₀) γ.primePrimeDef_2 := by
  have h₁ := convex_measure_prop_lem_1126 hM h.IsConvexMeasureExistsPred58 (convex_measure_eq_lem_6972 γ) (convex_measure_le_lem_1916 γ) (MatrixLinearStateNs.init (abs_mem_lem_266 B))
  rwa [convex_measure_eq_lem_6742, h.convex_measure_eq_lem_410, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p B.m l) {E : ℝ}
  (hE : E ≤ tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 (.const l)).f 0) - convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 (.const l)) (B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2))
  (hcap : convexMeasureDef_660 B (zmodZmodDef_10 a z₀) (ConvexMeasureNs884.const l).primePrimeDef_2 ≤ p * ((p + 1) * E))
include hl hE hcap
theorem ConvexMeasureNs2.convex_measure_le_lem_44 : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((convex_measure_prop_lem_1024 hM h.IsConvexMeasureExistsPred58 (convex_measure_eq_lem_6972 _) (convex_measure_le_lem_1916 (.const l)) (convex_measure_prop_lem_164 hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have core_arithmetic_prop_lem_1342 : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((ConvexMeasureNs884.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [core_arithmetic_prop_lem_1342]; ring, abs_of_pos hε₀]) (MatrixLinearStateNs.init (abs_mem_lem_266 B))
  rw [convex_measure_eq_lem_6742, h.convex_measure_eq_lem_410, show η / l * ε = t * η by rw [core_arithmetic_prop_lem_1342]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem ConvexMeasureNs2.convex_measure_le_lem_2372 :
    0 ≤ zmodDef_58 (zmodZmodDef_10 a z₀) (ConvexMeasureNs884.const l).primePrimeDef_2 (MatrixLinearStateNs.init (abs_mem_lem_266 B)) (ConvexMeasureNs884.const l).primePrimeDef_2 := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((convex_measure_prop_lem_1024 hM h.IsConvexMeasureExistsPred58 (convex_measure_eq_lem_6972 _) (convex_measure_le_lem_1916 (.const l)) (convex_measure_prop_lem_164 hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have core_arithmetic_prop_lem_1342 : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (ConvexMeasureNs884.const (p := p) l).primePrimeDef_2 with hc
  set h_eq_hyp_6376 := (ConvexMeasureNs884.const (p := p) l).smul p with h_step_hyp_51394
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ h_eq_hyp_6376.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (convex_measure_le_lem_1916 _ μ hμ).1
  have h₁ := (hε (h_eq_hyp_6376.convexMeasureDef_20 (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (convex_measure_le_lem_1916 _ μ hμ).1
    rw [convex_measure_eq_lem_104, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, card_eq_lem, NNReal.coe_mul,
      abs_of_nonneg (by positivity), core_arithmetic_prop_lem_1342]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).core_arithmetic_le_lem_86
    (convex_measure_prop_lem_522 B (ψ := h_eq_hyp_6376) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (MatrixLinearStateNs.init (abs_mem_lem_266 B))
  rw [h_step_hyp_51394, convex_measure_eq_lem_6742, convex_measure_eq_lem_6742, h.convex_measure_eq_lem_410 _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [core_arithmetic_prop_lem_1342, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem ConvexMeasureNs2.convex_measure_eq_zero_lem_638 :
    norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 0) ^ 2 ≤ tensorLiouvilleDef_126 z₀ ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.convex_measure_le_lem_2372 hM hl hE hcap
  have h₂ := convex_measure_prop_lem_1126 hM h.IsConvexMeasureExistsPred58 (convex_measure_eq_lem_6972 (.const l)) (ψ := (ConvexMeasureNs884.const l).primePrimeDef_2)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (MatrixLinearStateNs.init (abs_mem_lem_266 B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.convex_measure_eq_lem_410, convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.convex_measure_le_lem_44 hM hl hE hcap) h₃⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
