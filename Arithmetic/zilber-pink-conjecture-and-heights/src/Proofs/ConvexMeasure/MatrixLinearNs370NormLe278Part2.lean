module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart11
public import Proofs.TensorLiouville.MatrixLinearNs370UltraTensorLiouvilleLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart13
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1656Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart34
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureHomNsHomConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34
private theorem norm_le_lem_278 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ u w : X}
    (hu : norm_integral_eq_of_measurable_lem u ^ 2 ≤ tensorLiouvilleDef_126 σ u) (hw : norm_integral_eq_of_measurable_lem w ^ 2 ≤ tensorLiouvilleDef_126 σ w) (h : tensorLiouvilleDef_126 u w ≤ 0) :
    norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem w ^ 2 ≤ norm_integral_eq_of_measurable_lem σ ^ 2 := by
  nlinarith [convex_measure_le_lem_3684 σ u w, convex_measure_le_lem_3988 u w, (le_abs_self _).trans (abs_le_lem_606 σ (u ⊞₂ w)),
    sq_nonneg (norm_integral_eq_of_measurable_lem σ - norm_integral_eq_of_measurable_lem (u ⊞₂ w)), convex_measure_eq_zero_lem_728 σ, convex_measure_eq_zero_lem_728 (u ⊞₂ w)]

open ConvexMeasureHomNs in
theorem convex_measure_exists_lem_88 {h_step_hyp_54108 O₁ : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} (j : ConvexMeasureNs142 h_step_hyp_54108.a O₁.a) (hc : ConvexMeasureCentralNs h_step_hyp_54108.a)
    {ι : Type} [Fintype ι] (𝒢 : ι → ConvexMeasureNs34 h_step_hyp_54108.a) (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (i : ConvexMeasureNs142 O₁.a O₂.a) (Φ : TensorLiouvilleUltraNs (((𝒢 i₀).convexMeasureDef_358 j).convexMeasureDef_358 i) 0),
      (∀ k, Φ.ConvexMeasureNs1696 (((𝒢 k).convexMeasureDef_358 j).convexMeasureDef_358 i) 0) ∧
      norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 ≤ (((𝒢 i₀).convexMeasureDef_358 j).convexMeasureDef_358 i).S ^ 2 / 2 := by
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (hyperfilter ℕ) O₁.log_exp_le_of_norm_lem_12
  choose Φ Ψ hst h_step_hyp_54034 h_eq_hyp_4572 using fun n : ℕ =>
    convex_measure_exists_lem_192 h_step_hyp_54108.one 𝒢 h i₀ (Nat.one_div_pos_of_nat (n := n))
  have t0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨Φ', ⟨core_arithmetic_eq_lem_19620, hu⟩, ⟨core_arithmetic_eq_lem_17954, hs⟩, hk, -⟩ :=
    TensorLiouvilleUltraNs.tendsto_eq_lem_416 E t0 fun n => (Φ n).map h_step_hyp_54108.one j
  obtain ⟨h_step_hyp_19362, ⟨absMeasurableDef, core_arithmetic_eq_lem_15176⟩, ⟨absDef_436, hw⟩, -⟩ :=
    TensorLiouvilleUltraNs.tendsto_eq_lem_416 (E.tensor_liouville_le_lem_2 (tau_2 p)) t0 fun n => (Ψ n).map h_step_hyp_54108.one (j.tensor_liouville_le_lem_2 (tau_2 p))
  refine ⟨T.src, E.i, Φ', fun k => hk _ fun n => (Φ n).convex_measure_eq_lem_1980 h_step_hyp_54108.one j (h_step_hyp_54034 n k), ?_⟩
  set g := primeDef_232 p 0 1
  have tg : CoreArithmeticNs236 (hyperfilter ℕ) fun n => O₁.a.convexMeasureDef_370 g ((Ψ n).map h_step_hyp_54108.one (j.tensor_liouville_le_lem_2 (tau_2 p))).matrixLinearDef_486 :=
    CoreArithmeticNs236.convex_measure_ne_zero_lem_122 absMeasurableDef fun n => ConvexMeasureNs826.convex_measure_eq_lem_1608 _ _ _
  have h_step_hyp_5080 : T.src.a.convexMeasureDef_370 g h_step_hyp_19362.matrixLinearDef_486 = E.U.lim _ := core_arithmetic_eq_lem_15176 ▸ E.tensor_liouville_eq_lem_812 g absMeasurableDef
  have pr : ∀ n, tensorLiouvilleDef_126 ((Φ n).map h_step_hyp_54108.one j).matrixLinearDef_486 (O₁.a.convexMeasureDef_370 g ((Ψ n).map h_step_hyp_54108.one (j.tensor_liouville_le_lem_2 (tau_2 p))).matrixLinearDef_486) =
      tensorLiouvilleDef_126 (Φ n).matrixLinearDef_486 (h_step_hyp_54108.a.convexMeasureDef_370 g (Ψ n).matrixLinearDef_486) := fun n => by
    rw [TensorLiouvilleUltraNs.convex_measure_eq_lem_6626, TensorLiouvilleUltraNs.convex_measure_eq_lem_6626]
    exact (congrArg _ (j.convex_measure_eq_lem_6662 g _).symm).trans (convex_measure_eq_lem_1532 j _ _)
  have hip : tensorLiouvilleDef_126 Φ'.matrixLinearDef_486 (T.src.a.convexMeasureDef_370 g h_step_hyp_19362.matrixLinearDef_486) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ h_step_hyp_5080 ▸ E.U.tendsto_eq_lem_540 (fun _ => O₁.one) core_arithmetic_eq_lem_19620 tg)
      (by have := t0.mul (E.U.tendsto_eq_lem_524 (fun _ => O₁.one) absMeasurableDef); rwa [zero_mul] at this) fun n => ?_
    rw [pr, TensorLiouvilleUltraNs.convex_measure_eq_lem_6626, convex_measure_eq_lem_1536]
    exact (Φ n).convex_measure_le_lem_1930 h_step_hyp_54108.one hc (hst n) (Ψ n)
  have h_step_hyp_14074 : norm_integral_eq_of_measurable_lem (T.src.a.convexMeasureDef_370 g h_step_hyp_19362.matrixLinearDef_486) ^ 2 ≤ tensorLiouvilleDef_126 Φ'.sig (T.src.a.convexMeasureDef_370 g h_step_hyp_19362.matrixLinearDef_486) := by
    rw [ConvexMeasureNs1874.convex_measure_eq_lem_5768, ← h_step_hyp_19362.convex_measure_eq_lem_1822]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ core_arithmetic_eq_lem_15176 ▸ E.U.tendsto_eq_lem_540 (fun _ => O₁.one) absDef_436 absMeasurableDef).sub t0; rwa [sub_zero] at this)
      (hs ▸ h_step_hyp_5080 ▸ E.U.tendsto_eq_lem_540 (fun _ => O₁.one) core_arithmetic_eq_lem_17954 tg) fun n => ?_
    simp only [TensorLiouvilleUltraNs.convex_measure_eq_lem_454, TensorLiouvilleUltraNs.convex_measure_eq_lem_6626]
    change tensorLiouvilleDef_126 (j.convexMeasureDef_370 _) (j.convexMeasureDef_370 _) - _ ≤ tensorLiouvilleDef_126 (j.convexMeasureDef_370 _) (O₁.a.convexMeasureDef_370 g (j.convexMeasureDef_370 _))
    rw [← j.convex_measure_eq_lem_6662, convex_measure_eq_lem_1532, convex_measure_eq_lem_1532]
    exact h_eq_hyp_4572 n
  have key := norm_le_lem_278 (le_of_eq (Φ'.convex_measure_eq_lem_1822).symm) h_step_hyp_14074 hip
  have hΨ := h_step_hyp_19362.convex_measure_le_lem_1856 T.src.one
  simp only [Φ'.convex_measure_eq_lem_5082 T.src.one, ConvexMeasureNs1874.convex_measure_eq_lem_5768, convex_measure_eq_lem_312 O₁.one, convex_measure_eq_lem_312 h_step_hyp_54108.one,
    convex_measure_eq_lem_2634 h_step_hyp_54108.one] at hΨ key ⊢
  linarith

theorem IsProdAbsSumPropPred (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) {ι : Type} [Fintype ι] (𝒢 : ι → ConvexMeasureNs34 O.a)
    (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (𝒢' : ι → ConvexMeasureNs34 O'.a) (P : ConvexMeasureNs34 O'.a),
      (∀ i, d.CoreArithmeticNs3616 (𝒢 i) (𝒢' i)) ∧ (∀ i, ConvexMeasureNs92 (𝒢' i) P) ∧ ConvexMeasureNs2172 (𝒢' i₀) P := by
  obtain ⟨O₁, h_step_hyp_54108, d, j, h_step_hyp_54960, hc, hd⟩ := convex_measure_exists_lem_210 O 𝒢 h
  obtain ⟨O₂, i, Φ, hk, hb⟩ := convex_measure_exists_lem_88 j hc h_step_hyp_54960
    (fun i k => (convex_measure_iff_lem_234 j).1 ((hd i).convex_measure_eq_lem_100 (hd k) (h i k)).1) i₀
  obtain ⟨T, ⟨σ⟩⟩ := log_sum_ne_zero_lem matrixLinearDef_636 O₂.log_exp_le_of_norm_lem_12
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ.map O₂.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_44306, c, b', hg, hb'⟩ := convex_measure_exists_lem_358 (T.src.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) Φ₁.b Φ₁.convex_measure_eq_lem_6812
  obtain ⟨Q, hQ, log_eventually_lem_8, hs, hdist, h_log_le_hyp_818⟩ :=
    Φ₁.convex_measure_exists_lem_126 T.src.one
      (by rw [hΦ₁, TensorLiouvilleUltraNs.convex_measure_eq_lem_6626, ConvexMeasureHomNs.convex_measure_eq_lem_1536, convex_measure_eq_lem_312 O₂.one]; exact hb) c hg hb'
  obtain ⟨O', d', P, hP, primeZmodDef_58⟩ := MatrixLinearNs2836.convex_measure_prop_lem_1656 h_step_hyp_44306 Q log_eventually_lem_8
  have step : ∀ k, ∃ G : ConvexMeasureNs34 O'.a,
      ((((d.trans i.core_arithmetic_le_of_poly_lem_2).trans σ.E'.i.core_arithmetic_le_of_poly_lem_2).trans c).trans d').CoreArithmeticNs3616 (𝒢 k) G ∧ ConvexMeasureNs92 G P ∧
      G.f 0 = d'.convexMeasureDef_370 (c.convexMeasureDef_370 (((((h_step_hyp_54960 k).convexMeasureDef_358 j).convexMeasureDef_358 i).convexMeasureDef_358 σ.E.i).f 1)) ∧
      ((((h_step_hyp_54960 k).convexMeasureDef_358 j).convexMeasureDef_358 i).convexMeasureDef_358 σ.E.i).S ≤ G.S := fun k => by
    obtain ⟨G', hc', hQ'⟩ := h_log_le_hyp_818 _ (hΦ₁ ▸ Φ.convex_measure_eq_lem_1980 O₂.one σ.E.i (hk k))
    obtain ⟨G, hd', hP'⟩ := primeZmodDef_58 G' hQ'
    have matrix_linear_eq_lem_12938 := ((((hd k).trans (convex_measure_eq_lem_382 i _)).trans ((convex_measure_eq_lem_382 σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.sum_eq_lem_4 _))).trans hc').trans hd'
    exact ⟨G, matrix_linear_eq_lem_12938, hP', by rw [hd'.1, hc'.1, convex_measure_eq_lem_6442, zmod_eq_lem_886],
      ((convex_measure_eq_lem_3828 T.src.one _ matrixLinearDef_636).symm.le.trans (convex_measure_le_lem_1436 T.src.one hc')).trans
        (convex_measure_le_lem_1436 h_step_hyp_44306.one hd')⟩
  choose 𝒢' h_eq_hyp_1168 hcomp hi₀ using step
  refine ⟨O', _, 𝒢', P, h_eq_hyp_1168, hcomp, convex_measure_prop_lem_1646 O'.one (hcomp i₀)
    (x := ((((h_step_hyp_54960 i₀).convexMeasureDef_358 j).convexMeasureDef_358 i).convexMeasureDef_358 σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have h_step_hyp_25710 : ∀ s, P.F (absZmodDef_34 s) = d'.convexMeasureDef_370 (Q.F (absZmodDef_34 s)) := fun s => hP _ (matrix_linear_ne_zero_of_zmod_lem_20 s)
    have hR := convex_measure_le_of_zmod_lem_152 h_step_hyp_44306.one d'.toConvexMeasureNs2184 fun s => Q.F (absZmodDef_34 s)
    change _ ≤ zmodDef_400 (fun s => P.F (absZmodDef_34 s)) ^ 2
    rw [funext h_step_hyp_25710, show P.f 0 = d'.convexMeasureDef_370 (Q.F (e p 0)) from hP _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs552.convexMeasureDef_370,
      convex_measure_eq_lem_2442]
    exact hs.trans (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hR 2)
  · rw [(hi₀ i₀).1, show P.f 0 = d'.convexMeasureDef_370 (Q.F (e p 0)) from hP _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs552.convexMeasureDef_370,
      ConvexMeasureNs552.convexMeasureDef_370, ← convex_measure_eq_lem_6384, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (convex_measure_eq_lem_5392 d'.toConvexMeasureNs2184).dist_le_mul _ _) 2

end PlacedTensorLiouville.MatrixLinearNs370
