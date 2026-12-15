module

public import Proofs.ConvexMeasure.ConvexMeasureNs1174IntegralMeasurableLt8

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1174
open ConvexMeasureNs884

section CoreArithmeticNs3992
variable {T a : ℝ} [Fact (0 < T)]
theorem integral_exists_of_measurable_abs_lem (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set F : AddCircle T → ℝ := AddCircle.liftIco T a f
  have hF : Measurable F := (hf.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIco T a).measurable
  set n : Measure (AddCircle T) := m.map (↑)
  have hF₂ : MemLp F 2 n := .of_bound hF.aestronglyMeasurable C (.of_forall fun z => hC _ (AddCircle.equivIco T a z).2)
  have dense := (ContinuousMap.toLp_denseRange ℝ n (p := 2) ℝ ENNReal.ofNat_ne_top).dense_image
    (ContinuousMap.toLp 2 n ℝ).continuous (dense_iff_closure_eq.2 hL)
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hd⟩ := dense.exists_dist_lt (hF₂.toLp F) (Real.sqrt_pos.2 hε)
  refine ⟨θ, hθ, ?_⟩
  have e₁ : ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ z, (F z - θ z) ^ 2 ∂n := by
    rw [integral_map (f := fun z => (F z - θ z) ^ 2) AddCircle.measurable_mk'.aemeasurable
      ((hF.sub θ.continuous.measurable).pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from h).mono fun μ hμ => ?_)
    simp only [F, AddCircle.liftIco_coe_apply hμ]
  have e₂ : ∫ z, (F z - θ z) ^ 2 ∂n = dist (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ), hF₂.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) n θ] with z h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e₁, e₂]
  exact (Real.lt_sqrt dist_nonneg).1 hd
end CoreArithmeticNs3992

variable {p : ℕ} (R : ConvexMeasureNs884 (p := p) → ConvexMeasureNs884 (p := p) → Prop)
def CoreArithmeticNs42 (θ : ℝ → ℝ) : Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure Closed2 [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.convexMeasureDef_20 γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).primePrimeDef_36.add (const l).primeDef_106) (.const 0)
variable {R} [Fact p.Prime] (H : Closed2 R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem CoreArithmeticNs42.congr (h : CoreArithmeticNs42 R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : CoreArithmeticNs42 R θ' :=
  let ⟨γ, γ', hR, h⟩ := h
  ⟨γ, γ', hR, fun μ hμ => (e μ hμ).trans (h μ hμ)⟩
namespace Closed2
include H
theorem artin_galois_eventually_lem_68 (h : CoreArithmeticNs42 R θ) (h' : CoreArithmeticNs42 R θ') : CoreArithmeticNs42 R fun μ => θ μ + θ' μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  obtain ⟨δ, δ', hR', h'⟩ := h'
  refine ⟨_, _, H.add _ _ _ _ hR hR', fun μ hμ => ?_⟩
  change θ μ + θ' μ = (γ.1 μ + δ.1 μ : ℝ) - (γ'.1 μ + δ'.1 μ : ℝ)
  rw [h μ hμ, h' μ hμ]
  ring
theorem convex_measure_eq_lem_6374 (h : CoreArithmeticNs42 R θ) : CoreArithmeticNs42 R fun μ => -θ μ :=
  let ⟨_, _, hR, h⟩ := h
  ⟨_, _, H.neg _ _ hR, fun μ hμ => (congrArg Neg.neg (h μ hμ)).trans (neg_sub _ _)⟩
theorem convex_measure_eq_lem_1528 (c : ℝ≥0) (h : CoreArithmeticNs42 R θ) : CoreArithmeticNs42 R fun μ => c * θ μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.smul c _ _ hR, fun μ hμ => ?_⟩
  change c * θ μ = (c * γ.1 μ : ℝ) - (c * γ'.1 μ : ℝ)
  rw [h μ hμ, mul_sub]
theorem combinatorics_graph_eventually_lem_20 (c : ℝ) (h : CoreArithmeticNs42 R θ) : CoreArithmeticNs42 R fun μ => c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact H.convex_measure_eq_lem_1528 ⟨c, hc⟩ h
  · exact (H.convex_measure_eq_lem_1528 ⟨-c, neg_nonneg.2 hc⟩ (H.convex_measure_eq_lem_6374 h)).congr fun μ _ => (neg_mul_neg c (θ μ)).symm
theorem convex_measure_eq_lem_6118 (h : CoreArithmeticNs42 R θ) : CoreArithmeticNs42 R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.pos _ _ hR, fun μ hμ => ?_⟩
  change max (θ μ) 0 = ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) - 0
  rw [h μ hμ, sub_zero, NNReal.coe_sub_def]
theorem convex_measure_eq_lem_5666 (h : CoreArithmeticNs42 R θ) (h' : CoreArithmeticNs42 R θ') : CoreArithmeticNs42 R fun μ => max (θ μ) (θ' μ) :=
  (H.artin_galois_eventually_lem_68 (H.convex_measure_eq_lem_6118 (H.artin_galois_eventually_lem_68 h (H.convex_measure_eq_lem_6374 h'))) h').congr fun μ _ => by
    rw [← max_add_add_right, neg_add_cancel_right, zero_add]
theorem convex_measure_eq_lem_7490 (h : CoreArithmeticNs42 R θ) (h' : CoreArithmeticNs42 R θ') : CoreArithmeticNs42 R fun μ => min (θ μ) (θ' μ) :=
  (H.convex_measure_eq_lem_6374 (H.convex_measure_eq_lem_5666 (H.convex_measure_eq_lem_6374 h) (H.convex_measure_eq_lem_6374 h'))).congr fun μ _ => by rw [max_neg_neg, neg_neg]
theorem artin_galois_eventually_lem_128 (c : ℝ) : CoreArithmeticNs42 R fun _ => c :=
  (H.combinatorics_graph_eventually_lem_20 c (θ := fun _ => 1) ⟨_, _, H.one, fun _ _ => (sub_zero _).symm⟩).congr fun _ _ => (mul_one c).symm
theorem convex_measure_le_lem_3002 {l : ℝ} (hl : 0 < l) : CoreArithmeticNs42 R (sumDef_72 p l) := by
  lift l to ℝ≥0 using hl.le
  refine ⟨_, _, H.star l hl, fun μ hμ => ?_⟩
  have hc : 0 ≤ logPrimeDef_8 p l μ := hl.le.trans (convex_measure_le_lem_1618 hl (one_pos.trans_le hμ.1)).1
  change sumDef_72 p l μ = (((logPrimeDef_8 p l μ).toNNReal - (p + 1) / 2 * l : ℝ≥0) : ℝ) +
    (((p + 1) / 2 * l - (logPrimeDef_8 p l μ).toNNReal : ℝ≥0) : ℝ) - 0
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def, Real.coe_toNNReal _ hc, sub_zero, sumDef_72]
  push_cast
  rw [mul_div_right_comm, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, add_comm]
end Closed2

instance h_step_hyp_19080 : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 measurable_lt_lem_8⟩
def IsConvexMeasureLePred32 {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (sumDef_72 p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, sumDef_72, sumDef_72, ← abs_lt_lem_44 one_pos hl, mul_one])
    ((cont_eq_lem_128 hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
theorem convex_measure_eq_lem_7258 {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) : IsConvexMeasureLePred32 (p := p) hl μ = sumDef_72 p l μ :=
  AddCircle.liftIco_coe_apply (a := (1 : ℝ)) (p := (p : ℝ) - 1) (f := sumDef_72 p l) (by rwa [add_sub_cancel])
theorem convex_measure_iff_lem_328 {μ ν : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    sumDef_72 p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := measurable_lt_lem_8
  have hμ₀ : 0 < μ := one_pos.trans_le hμ.1
  have hl : 0 < 2 * μ / (p + 1) := by positivity
  rw [sumDef_72, abs_eq_zero, sub_eq_zero, show (p + 1) * (2 * μ / (p + 1)) / 2 = μ by field_simp]
  constructor
  · intro e
    rw [log_le_lem_682 hl] at e
    have h₀ := CoreArithmeticNs264.convex_measure_mem_lem_14 hp (one_pos.trans_le hν.1) (t := 1) (m := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉)
      (n := 0) (by rw [← e, mul_one]; exact hμ) ⟨by simpa using hν.1, by simpa using hν.2⟩
    rw [e, h₀, zpow_zero, mul_one]
  · rintro rfl
    refine (convex_measure_eq_lem_7144 hl ?_ ?_).symm
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith

theorem Closed2.abs_eq_lem_20 (H : Closed2 R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | CoreArithmeticNs42 R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨.const _ 0, H.artin_galois_eventually_lem_128 0⟩ (fun f hf g hg => H.convex_measure_eq_lem_7490 hf hg)
    (fun f hf g hg => H.convex_measure_eq_lem_5666 hf hg) fun v x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨.const _ (v x), H.artin_galois_eventually_lem_128 _, rfl, rfl⟩
  have lift : ∀ z : AddCircle ((p : ℝ) - 1), ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle ((p : ℝ) - 1)) = z := fun z =>
    ⟨_, by simpa using (AddCircle.equivIco _ 1 z).2, (AddCircle.equivIco _ 1).symm_apply_apply z⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := div_pos (by linarith [hμ.1]) (by positivity)
  have h_lt_hyp_968 : sumDef_72 p (2 * μ / (p + 1)) ν ≠ 0 := fun e => hxy (by rw [(convex_measure_iff_lem_328 hμ hν).1 e])
  refine ⟨.const _ (v μ) + ((v ν - v μ) / sumDef_72 p (2 * μ / (p + 1)) ν) • IsConvexMeasureLePred32 hl.le,
    H.artin_galois_eventually_lem_68 (H.artin_galois_eventually_lem_128 _) (H.combinatorics_graph_eventually_lem_20 _ ((H.convex_measure_le_lem_3002 hl).congr fun _ h => convex_measure_eq_lem_7258 _ h)), ?_, ?_⟩
  · change v μ + _ * IsConvexMeasureLePred32 hl.le μ = _
    rw [convex_measure_eq_lem_7258 _ hμ, (convex_measure_iff_lem_328 hμ hμ).2 rfl, mul_zero, add_zero]
  · change v μ + _ * IsConvexMeasureLePred32 hl.le ν = _
    rw [convex_measure_eq_lem_7258 _ hν, div_mul_cancel₀ _ h_lt_hyp_968, add_sub_cancel]

theorem Closed2.polynomial_rings_prop_of_mvpoly_poly_lem_470 (H : Closed2 R) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    (γ γ' : ConvexMeasureNs884 (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', hR, hθ⟩, hε⟩ := integral_exists_of_measurable_abs_lem (a := 1) _ H.abs_eq_lem_20 (m := m)
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real) (C := C + C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have h₁ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
      have h₂ : (γ'.1 μ : ℝ) ≤ C' := hC' ⟨μ, hμ, rfl⟩
      refine (abs_sub _ _).trans ?_
      rw [NNReal.abs_eq, NNReal.abs_eq]
      exact add_le_add h₁ h₂) hε
  refine ⟨δ, δ', hR, lt_of_eq_of_lt (integral_congr_ae ?_) hε⟩
  exact (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ => by simp only [← hθ μ hμ, Pi.sub_apply]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1174
