module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1768ConvexMeasureLePart2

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
  | lim _ _ hB _ h₁ => exact hB W h₁
theorem CoreArithmeticNs42.convex_measure_eq_lem_504 (h : CoreArithmeticNs42 E e A f) (hW : ∀ i, ConvexMeasureNs92 (E i) W)
    (hw : ∀ i, convex_measure_eq_lem_828 (E i) W = ⟪e i, w⟫_ℝ) : convex_measure_eq_lem_828 A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs hA hB h₁ h₂ => rw [hs.convex_measure_eq_lem_828 (hA.convex_measure_eq_lem_100 hW) (hB.convex_measure_eq_lem_100 hW), h₁, h₂, inner_add_left]
  | diff hs hA hC h₁ h₂ =>
    rw [inner_sub_left, ← h₁, ← h₂,
      hs.convex_measure_eq_lem_828 (hA.convex_measure_eq_lem_100 hW) (hs.convex_measure_eq_lem_5748 (hA.convex_measure_eq_lem_100 hW) (hC.convex_measure_eq_lem_100 hW))]
    ring
  | smul c _ h₁ => rw [convex_measure_eq_lem_2292, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.convex_measure_eq_lem_828 W) ((hf.inner tendsto_const_nhds).congr fun k => (h₁ k).symm)
variable (hc : ∀ i j, ConvexMeasureNs92 (E i) (E j)) (he : ∀ i j, convex_measure_eq_lem_828 (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem CoreArithmeticNs42.mvpoly_poly_eq_lem_28 (h : CoreArithmeticNs42 E e A f) (h' : CoreArithmeticNs42 E e B g) : ConvexMeasureNs92 A B ∧ convex_measure_eq_lem_828 A B = ⟪f, g⟫_ℝ := by
  have hB : ∀ i, ConvexMeasureNs92 (E i) B := fun i => (h'.convex_measure_eq_lem_100 fun j => hc j i).symm
  refine ⟨h.convex_measure_eq_lem_100 hB, h.convex_measure_eq_lem_504 hB fun i => ?_⟩
  rw [convex_measure_eq_lem_6982, h'.convex_measure_eq_lem_504 (fun j => hc j i) (fun j => he j i), real_inner_comm]
theorem CoreArithmeticNs42.convex_measure_eq_lem_124 (h : CoreArithmeticNs42 E e A f) (h' : CoreArithmeticNs42 E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, convex_measure_eq_lem_7076, (h.mvpoly_poly_eq_lem_28 hc he h).2, (h'.mvpoly_poly_eq_lem_28 hc he h').2,
    (h.mvpoly_poly_eq_lem_28 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring
theorem closed_abs_exists_lem_4 : IsClosed {f | ∃ A, CoreArithmeticNs42 E e A f} := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨f, hf, hfg⟩ := mem_closure_iff_seq_limit.1 hg
  choose A hA using hf
  obtain ⟨Y, h₁, h₂, h₃⟩ := tendsto_eq_lem_416 A (fun m k => ((hA m).mvpoly_poly_eq_lem_28 hc he (hA k)).1) (by
    simpa only [Metric.cauchySeq_iff, fun m k => (hA m).convex_measure_eq_lem_124 hc he (hA k)] using hfg.cauchySeq)
  exact ⟨Y, .lim hA (And.intro h₁ h₂) h₃ hfg⟩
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
  rw [h₁, h₂, RCLike.inner_apply', conj_trivial]
theorem matrix_eq_lem_1502 [IsFiniteMeasure n] (E : ℝ → ConvexMeasureNs34 a) (hc : ∀ s t, ConvexMeasureNs92 (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → convex_measure_eq_lem_828 (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, ConvexMeasureNs92 (E t) W) → ∀ φ, ConvexMeasureNs1540 n φ → ConvexMeasureNs92 (J.I φ) W := by
  have he : ∀ s t, convex_measure_eq_lem_828 (E s) (E t) =
      ⟪propIndicator n (measurableSet_Iic (a := s)), propIndicator n (measurableSet_Iic (a := t))⟫_ℝ := fun s t => by
      rw [propIndicator, propIndicator, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic]
      rcases le_total s t with h | h
      · rw [hip s t h, inf_of_le_left h]
      · rw [convex_measure_eq_lem_6982, hip t s h, inf_of_le_right h]
  have hrep : ∀ φ (hφ : ConvexMeasureNs1540 n φ),
      ∃ A, CoreArithmeticNs42 E (fun t => propIndicator n (measurableSet_Iic (a := t))) A (hφ.1.toLp φ) :=
    fun φ hφ => convex_measure_prop_of_closed_lem_2 (C := {v | ∃ A, CoreArithmeticNs42 E _ A v}) (closed_abs_exists_lem_4 hc he)
      (fun _ ⟨A, hA⟩ _ ⟨B, hB⟩ => ⟨_, .sum (convex_measure_eq_lem_3594 (hA.mvpoly_poly_eq_lem_28 hc he hB).1) hA hB⟩)
      (fun c _ ⟨A, hA⟩ => ⟨_, .smul c hA⟩) (fun s t h => by
        obtain ⟨Y, hY⟩ := hle s t h
        refine ⟨Y, ?_⟩
        convert CoreArithmeticNs42.diff hY (.gen s) (.gen t) using 1
        rw [propIndicator, propIndicator, propIndicator, indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by
          rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 h)]))
      (by filter_upwards [hφ.1.coeFn_toLp, hφ.2] with x h₁ h₂; rw [h₁]; exact h₂)
  have : Nonempty (ConvexMeasureNs34 a) := ⟨E 0⟩
  choose! I hI using hrep
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).mvpoly_poly_eq_lem_28 hc he (hI _ hψ)).1, fun hφ hψ => ?_⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).convex_measure_eq_lem_100 hW⟩
  · rw [((hI _ hφ).mvpoly_poly_eq_lem_28 hc he (hI _ hψ)).2, integral_eq_lem]
  have hA : CoreArithmeticNs42 E _ (I ((Iic t).indicator 1)) (propIndicator n (measurableSet_Iic (a := t))) :=
    hI _ ⟨memLp_indicator_const 2 measurableSet_Iic 1 (.inr (measure_ne_top n _)),
      .of_forall (indicator_nonneg fun _ _ => zero_le_one)⟩
  have hp := hA.mvpoly_poly_eq_lem_28 hc he (.gen t)
  exact convex_measure_eq_zero_lem_1112 hp.1 (by rw [hp.2, (hA.mvpoly_poly_eq_lem_28 hc he hA).2, he]; linarith)
namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem convex_measure_prop_lem_1684 (hφ : ConvexMeasureNs1540 n φ) (hψ : ConvexMeasureNs1540 n ψ) (hχ : ConvexMeasureNs1540 n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    ConvexMeasureNs1172 (J.I φ) (J.I ψ) (J.I χ) := by
  have k : ∀ {ρ}, ConvexMeasureNs1540 n ρ →
      ∫ x, χ x * ρ x ∂n = ∫ x, φ x * ρ x ∂n + ∫ x, ψ x * ρ x ∂n := fun hρ => by
    rw [← integral_add (hφ.integrable_abs_integral_eq_lem hρ) (hψ.integrable_abs_integral_eq_lem hρ)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, add_mul])
  exact convex_measure_prop_lem_1096 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ)
    (by simp only [J.tensorLiouvilleDef_126, *, k hφ]) (by simp only [J.tensorLiouvilleDef_126, *, k hψ]) (by simp only [J.tensorLiouvilleDef_126, *, k hχ])
theorem convex_measure_eq_lem_2526 (c : ℝ≥0) (hφ : ConvexMeasureNs1540 n φ) (hψ : ConvexMeasureNs1540 n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have k : ∀ {ρ}, ConvexMeasureNs1540 n ρ → ∫ x, ψ x * ρ x ∂n = c * ∫ x, φ x * ρ x ∂n := fun _ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, mul_assoc])
  refine convex_measure_eq_zero_lem_1112 (convex_measure_eq_lem_284 (J.compat hψ hφ) c) ?_
  rw [convex_measure_eq_lem_2292, convex_measure_eq_lem_5060, convex_measure_eq_lem_5060, J.tensorLiouvilleDef_126 hψ hψ, J.tensorLiouvilleDef_126 hφ hφ, J.tensorLiouvilleDef_126 hψ hφ, k hψ,
    k hφ, ← J.tensorLiouvilleDef_126 hφ hψ, convex_measure_eq_lem_6982, J.tensorLiouvilleDef_126 hψ hφ, k hφ]
  linarith
theorem sum_eq_lem_4 (hφ : ConvexMeasureNs1540 n φ) (hψ : ConvexMeasureNs1540 n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using J.convex_measure_eq_lem_2526 1 hφ hψ (h.mono fun x hx => by simp [hx])
end Integral

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
