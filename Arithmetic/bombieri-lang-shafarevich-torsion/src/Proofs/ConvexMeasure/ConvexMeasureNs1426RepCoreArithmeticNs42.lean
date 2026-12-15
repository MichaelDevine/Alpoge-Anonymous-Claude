module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1768ConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1768
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → ConvexMeasureNs34 a) (e : ι → H)
inductive CoreArithmeticNs42 : ConvexMeasureNs34 a → H → Prop
  | gen (i) : CoreArithmeticNs42 (E i) (e i)
  | sum {A B C f g} : ConvexMeasureNs1172 A B C → CoreArithmeticNs42 A f → CoreArithmeticNs42 B g → CoreArithmeticNs42 C (f + g)
  | diff {A B C f g} : ConvexMeasureNs1172 A B C → CoreArithmeticNs42 A f → CoreArithmeticNs42 C g → CoreArithmeticNs42 B (g - f)
  | smul {A f} (c : ℝ≥0) : CoreArithmeticNs42 A f → CoreArithmeticNs42 (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → ConvexMeasureNs34 a} {f : ℕ → H} {B g} : (∀ k, CoreArithmeticNs42 (A k) (f k)) → MatrixLinearNs2860 A B →
      (∀ W, (∀ k, ConvexMeasureNs92 (A k) W) → ConvexMeasureNs92 B W) → Tendsto f atTop (𝓝 g) → CoreArithmeticNs42 B g
variable {E e} {A B W : ConvexMeasureNs34 a} {f g w : H}
theorem CoreArithmeticNs42.convex_measure_eq_lem_100 (h : CoreArithmeticNs42 E e A f) (hW : ∀ i, ConvexMeasureNs92 (E i) W) : ConvexMeasureNs92 A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.convex_measure_eq_lem_100 h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.convex_measure_eq_lem_5748 h₁ h₂
  | smul c _ h₁ => exact convex_measure_eq_lem_7078 h₁ c
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem CoreArithmeticNs42.convex_measure_eq_lem_504 (h : CoreArithmeticNs42 E e A f) (hW : ∀ i, ConvexMeasureNs92 (E i) W) (hw : ∀ i, convex_measure_eq_lem_828 (E i) W = ⟪e i, w⟫_ℝ) :
    convex_measure_eq_lem_828 A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.convex_measure_eq_lem_828 (r₁.convex_measure_eq_lem_100 hW) (r₂.convex_measure_eq_lem_100 hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.convex_measure_eq_lem_828 (r₁.convex_measure_eq_lem_100 hW) (hs.convex_measure_eq_lem_5748 (r₁.convex_measure_eq_lem_100 hW) (r₂.convex_measure_eq_lem_100 hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [convex_measure_eq_lem_2292, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.convex_measure_eq_lem_828 W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, ConvexMeasureNs92 (E i) (E j)) (he : ∀ i j, convex_measure_eq_lem_828 (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem CoreArithmeticNs42.mvpoly_poly_eq_lem_28 (h : CoreArithmeticNs42 E e A f) (h' : CoreArithmeticNs42 E e B g) : ConvexMeasureNs92 A B ∧ convex_measure_eq_lem_828 A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, ConvexMeasureNs92 (E i) B := fun i => (h'.convex_measure_eq_lem_100 fun j => hc j i).symm
  refine ⟨h.convex_measure_eq_lem_100 h₁, h.convex_measure_eq_lem_504 h₁ fun i => ?_⟩
  rw [convex_measure_eq_lem_6982, h'.convex_measure_eq_lem_504 (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem CoreArithmeticNs42.convex_measure_eq_lem_124 (h : CoreArithmeticNs42 E e A f) (h' : CoreArithmeticNs42 E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, convex_measure_eq_lem_7076, (h.mvpoly_poly_eq_lem_28 hc he h).2, (h'.mvpoly_poly_eq_lem_28 hc he h').2,
    (h.mvpoly_poly_eq_lem_28 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem closed_abs_exists_lem_4 : IsClosed {f | ∃ A, CoreArithmeticNs42 E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have h_step_hyp_43414 : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).convex_measure_eq_lem_124 hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := tendsto_eq_lem_416 A (fun m k => ((hA m).mvpoly_poly_eq_lem_28 hc he (hA k)).1) h_step_hyp_43414
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
end Rep

variable {n : Measure ℝ}
structure Integral (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → ConvexMeasureNs34 a
  compat : ∀ {φ ψ}, ConvexMeasureNs1540 n φ → ConvexMeasureNs1540 n ψ → ConvexMeasureNs92 (I φ) (I ψ)
  tensorLiouvilleDef_126 : ∀ {φ ψ}, ConvexMeasureNs1540 n φ → ConvexMeasureNs1540 n ψ → convex_measure_eq_lem_828 (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n

theorem integral_eq_lem {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  simp [h₁, h₂, mul_comm]

theorem matrix_eq_lem_1502 [IsFiniteMeasure n] (E : ℝ → ConvexMeasureNs34 a) (hc : ∀ s t, ConvexMeasureNs92 (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → convex_measure_eq_lem_828 (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, ConvexMeasureNs92 (E t) W) → ∀ φ, ConvexMeasureNs1540 n φ → ConvexMeasureNs92 (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => propIndicator n (measurableSet_Iic (a := t))
  have matrix_linear_eq_zero_lem_1192 : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, propIndicator]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, convex_measure_eq_lem_828 (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, matrix_linear_eq_zero_lem_1192 s t h]
    · rw [convex_measure_eq_lem_6982, hip t s h, real_inner_comm, matrix_linear_eq_zero_lem_1192 t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, CoreArithmeticNs42 E e A f := fun f hf => by
    refine convex_measure_prop_of_closed_lem_2 (closed_abs_exists_lem_4 hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (convex_measure_eq_lem_3594 (hA.mvpoly_poly_eq_lem_28 hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert CoreArithmeticNs42.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, propIndicator]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : ConvexMeasureNs1540 n φ, CoreArithmeticNs42 E e A (h.1.toLp φ) := fun φ => by
    by_cases h : ConvexMeasureNs1540 n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).mvpoly_poly_eq_lem_28 hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).mvpoly_poly_eq_lem_28 hc he (hI _ hψ)).2.trans (integral_eq_lem _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).convex_measure_eq_lem_100 hW⟩
  have hφ : ConvexMeasureNs1540 n ((Iic t).indicator 1) := (ConvexMeasureNs1540.const zero_le_one).convex_measure_prop_of_measurable_lem_4 measurableSet_Iic
  have r₁ : CoreArithmeticNs42 E e (I _) (e t) := hI _ hφ
  have r₂ : CoreArithmeticNs42 E e (E t) (e t) := .gen t
  refine convex_measure_eq_zero_lem_1112 (r₁.mvpoly_poly_eq_lem_28 hc he r₂).1 ?_
  rw [(r₁.mvpoly_poly_eq_lem_28 hc he r₁).2, (r₂.mvpoly_poly_eq_lem_28 hc he r₂).2, (r₁.mvpoly_poly_eq_lem_28 hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem convex_measure_prop_lem_1684 (hφ : ConvexMeasureNs1540 n φ) (hψ : ConvexMeasureNs1540 n ψ) (hχ : ConvexMeasureNs1540 n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    ConvexMeasureNs1172 (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, ConvexMeasureNs1540 n ω → convex_measure_eq_lem_828 (J.I χ) (J.I ω) = convex_measure_eq_lem_828 (J.I φ) (J.I ω) + convex_measure_eq_lem_828 (J.I ψ) (J.I ω) := fun hω => by
    rw [J.tensorLiouvilleDef_126 hχ hω, J.tensorLiouvilleDef_126 hφ hω, J.tensorLiouvilleDef_126 hψ hω, ← integral_add (hφ.integrable_abs_integral_eq_lem hω) (hψ.integrable_abs_integral_eq_lem hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact convex_measure_prop_lem_1096 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem convex_measure_eq_lem_2526 (c : ℝ≥0) (hφ : ConvexMeasureNs1540 n φ) (hψ : ConvexMeasureNs1540 n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, ConvexMeasureNs1540 n ω → convex_measure_eq_lem_828 (J.I ψ) (J.I ω) = c * convex_measure_eq_lem_828 (J.I φ) (J.I ω) := fun hω => by
    rw [J.tensorLiouvilleDef_126 hψ hω, J.tensorLiouvilleDef_126 hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine convex_measure_eq_zero_lem_1112 (convex_measure_eq_lem_284 (J.compat hψ hφ) c) ?_
  rw [convex_measure_eq_lem_2292, convex_measure_eq_lem_5060, convex_measure_eq_lem_5060, key hψ, convex_measure_eq_lem_6982 (J.I φ) (J.I ψ), key hφ]
  linarith
theorem sum_eq_lem_4 (hφ : ConvexMeasureNs1540 n φ) (hψ : ConvexMeasureNs1540 n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using J.convex_measure_eq_lem_2526 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
