module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart3
public import Proofs.TensorLiouville.MatrixLinearNs370UltraTensorLiouvilleLe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart5
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1656
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart20
import Proofs.ConvexMeasure.ConvexMeasureNs1874ActionConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureHomNsHomConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34
private theorem norm_le_lem_278 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ u w : X}
    (hu : norm_integral_eq_of_measurable_lem u ^ 2 ≤ tensorLiouvilleDef_126 σ u) (hw : norm_integral_eq_of_measurable_lem w ^ 2 ≤ tensorLiouvilleDef_126 σ w) (h : tensorLiouvilleDef_126 u w ≤ 0) : norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem w ^ 2 ≤ norm_integral_eq_of_measurable_lem σ ^ 2 := by
  have h₁ := convex_measure_le_lem_3684 σ u w
  have h₂ := (le_abs_self _).trans (abs_le_lem_606 σ (u ⊞₂ w))
  have h₃ := convex_measure_le_lem_3988 u w
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem σ - norm_integral_eq_of_measurable_lem (u ⊞₂ w))]
open ConvexMeasureHomNs in
theorem convex_measure_exists_lem_88 {h_step_hyp_54108 O₁ : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} (j : ConvexMeasureNs142 h_step_hyp_54108.a O₁.a) (hc : ConvexMeasureCentralNs h_step_hyp_54108.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → ConvexMeasureNs34 h_step_hyp_54108.a) (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (i : ConvexMeasureNs142 O₁.a O₂.a) (Φ : TensorLiouvilleUltraNs (((𝒢 i₀).convexMeasureDef_358 j).convexMeasureDef_358 i) 0),
      (∀ k, Φ.ConvexMeasureNs1696 (((𝒢 k).convexMeasureDef_358 j).convexMeasureDef_358 i) 0) ∧
      norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 ≤ (((𝒢 i₀).convexMeasureDef_358 j).convexMeasureDef_358 i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ schemes_curves_eq_lem_248 abs_le_lem_984 cut using fun n => convex_measure_exists_lem_192 h_step_hyp_54108.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => TensorLiouvilleUltraNs.convex_measure_le_lem_1930 h_step_hyp_54108.one hc (Φ n) (schemes_curves_eq_lem_248 n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (hyperfilter ℕ) O₁.log_exp_le_of_norm_lem_12
  have one : ∀ _ : ℕ, O₁.M.mass_2 = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨primeZmodDef, hbl⟩, ⟨h_step_hyp_43442, h_le_hyp_1992⟩, hK, -⟩ := TensorLiouvilleUltraNs.tendsto_eq_lem_416 E hε fun n => (Φ n).map h_step_hyp_54108.one j
  obtain ⟨h_step_hyp_19362, ⟨h_step_hyp_44768, hbq⟩, ⟨h_step_hyp_24224, h_step_hyp_61072⟩, -⟩ :=
    TensorLiouvilleUltraNs.tendsto_eq_lem_416 (E.tensor_liouville_le_lem_2 (tau_2 p)) hε fun n => (Ψ n).map h_step_hyp_54108.one (j.tensor_liouville_le_lem_2 (tau_2 p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).convex_measure_eq_lem_1980 h_step_hyp_54108.one j (abs_le_lem_984 n k), ?_⟩
  simp only [TensorLiouvilleUltraNs.convex_measure_eq_lem_6626, TensorLiouvilleUltraNs.convex_measure_eq_lem_454, ConvexMeasureNs142.convex_measure_eq_lem_948] at primeZmodDef hbl h_step_hyp_43442 h_le_hyp_1992 h_step_hyp_44768 hbq h_step_hyp_24224 h_step_hyp_61072
  replace hbq : h_step_hyp_19362.matrixLinearDef_486 = E.U.lim fun n => j.convexMeasureDef_370 (Ψ n).matrixLinearDef_486 := hbq
  replace h_step_hyp_61072 : h_step_hyp_19362.sig = E.U.lim fun n => j.convexMeasureDef_370 (Ψ n).sig := h_step_hyp_61072
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.convexMeasureDef_370 (primeDef_232 p 0 1) h_step_hyp_19362.matrixLinearDef_486 := ⟨_, rfl⟩
  have h_step_hyp_3200 : w = E.U.lim fun n => j.convexMeasureDef_370 (h_step_hyp_54108.a.convexMeasureDef_370 (primeDef_232 p 0 1) (Ψ n).matrixLinearDef_486) := by
    simp only [hw, hbq, E.tensor_liouville_eq_lem_812 _ h_step_hyp_44768, j.convex_measure_eq_lem_6662]
  have absDef_436 : CoreArithmeticNs236 (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.convexMeasureDef_370 (h_step_hyp_54108.a.convexMeasureDef_370 (primeDef_232 p 0 1) (Ψ n).matrixLinearDef_486) :=
    h_step_hyp_44768.convex_measure_ne_zero_lem_122 fun n => by rw [j.convex_measure_eq_lem_6662]; exact ConvexMeasureNs826.convex_measure_eq_lem_1608 _ _ _
  have normSumDef_16 : norm_integral_eq_of_measurable_lem w = norm_integral_eq_of_measurable_lem h_step_hyp_19362.matrixLinearDef_486 := hw ▸ ConvexMeasureNs1874.convex_measure_eq_lem_5768 _ _ _
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 Φ'.matrixLinearDef_486 w ≤ 0 := by
    have lim := hε.mul (E.U.tendsto_eq_lem_524 one h_step_hyp_44768)
    rw [zero_mul] at lim
    rw [hbl, h_step_hyp_3200]
    refine le_of_tendsto_of_tendsto' (E.U.tendsto_eq_lem_540 one primeZmodDef absDef_436) lim fun n => ?_
    simpa only [convex_measure_eq_lem_1532, convex_measure_eq_lem_1536] using indep n
  have col : norm_integral_eq_of_measurable_lem w ^ 2 ≤ tensorLiouvilleDef_126 Φ'.sig w := by
    have lim := (E.U.tendsto_eq_lem_540 one h_step_hyp_24224 h_step_hyp_44768).sub hε
    have lim' := E.U.tendsto_eq_lem_540 one h_step_hyp_43442 absDef_436
    rw [sub_zero, ← h_step_hyp_61072, ← hbq, h_step_hyp_19362.convex_measure_eq_lem_1822, ← normSumDef_16] at lim
    rw [← h_le_hyp_1992, ← h_step_hyp_3200] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [convex_measure_eq_lem_1532] using cut n
  have sum := norm_le_lem_278 Φ'.convex_measure_eq_lem_1822.ge col matrix_linear_eq_zero_lem_1342
  have low := h_step_hyp_19362.convex_measure_le_lem_1856 T.src.one
  rw [convex_measure_eq_lem_312 O₁.one, convex_measure_eq_lem_312 h_step_hyp_54108.one, convex_measure_eq_lem_2634 h_step_hyp_54108.one] at low
  rw [Φ'.convex_measure_eq_lem_5082 T.src.one, normSumDef_16] at sum
  rw [convex_measure_eq_lem_312 O₁.one, convex_measure_eq_lem_312 h_step_hyp_54108.one] at sum ⊢
  linarith
theorem IsProdAbsSumPropPred (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) {ι : Type} [Fintype ι] (𝒢 : ι → ConvexMeasureNs34 O.a) (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (𝒢' : ι → ConvexMeasureNs34 O'.a) (P : ConvexMeasureNs34 O'.a),
      (∀ i, d.CoreArithmeticNs3616 (𝒢 i) (𝒢' i)) ∧ (∀ i, ConvexMeasureNs92 (𝒢' i) P) ∧ ConvexMeasureNs2172 (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := log_sum_ne_zero_lem matrixLinearDef_636 O.log_exp_le_of_norm_lem_12
  obtain ⟨O₁, h_step_hyp_54108, d₁, j, h_step_hyp_54960, hc, h₁⟩ := convex_measure_exists_lem_210 T.src (fun i => (𝒢 i).convexMeasureDef_358 σ.E.i)
    fun i k => (convex_measure_iff_lem_234 _).2 (h i k)
  have h₀ : ∀ i k, ConvexMeasureNs92 (h_step_hyp_54960 i) (h_step_hyp_54960 k) := fun i k =>
    (convex_measure_iff_lem_234 j).1 ((h₁ i).convex_measure_eq_lem_100 (h₁ k) ((convex_measure_iff_lem_234 _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := convex_measure_exists_lem_88 j hc h_step_hyp_54960 h₀ i₀
  obtain ⟨h_step_hyp_44306, c, b', hgr, hb'⟩ := convex_measure_exists_lem_358 (O₂.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) Φ.b Φ.convex_measure_eq_lem_6812
  obtain ⟨Q, -, h_norm_le_hyp_172, h_eq_hyp_2502, hdist, hG⟩ := Φ.convex_measure_exists_lem_126 O₂.one hb c hgr hb'
  obtain ⟨h_step_hyp_61884, h_step_hyp_28846, P, hP, hG'⟩ := Q.convex_measure_prop_lem_1656 h_step_hyp_44306 h_norm_le_hyp_172
  choose G₃ h_le_hyp_9182 hQ using fun k => hG _ (hK k)
  choose h_step_hyp_58272 h_step_hyp_18278 hcomp using fun k => hG' _ (hQ k)
  have matrix_linear_le_lem_378 : ∀ k, (σ.E'.i.core_arithmetic_le_of_poly_lem_2.trans ((d₁.tensor_liouville_le_lem_2 _).trans ((i₂.core_arithmetic_le_of_poly_lem_2.tensor_liouville_le_lem_2 _).trans (c.trans h_step_hyp_28846)))).CoreArithmeticNs3616
      (𝒢 k) (h_step_hyp_58272 k) := fun k =>
    ((convex_measure_eq_lem_382 σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.sum_eq_lem_4 (𝒢 k))).trans
      (((h₁ k).tensor_liouville_le_lem_2 matrixLinearDef_636).trans (((convex_measure_eq_lem_382 i₂ _).tensor_liouville_le_lem_2 matrixLinearDef_636).trans ((h_le_hyp_9182 k).trans (h_step_hyp_18278 k))))
  refine ⟨h_step_hyp_61884, _, h_step_hyp_58272, P, matrix_linear_le_lem_378, hcomp, convex_measure_prop_lem_1646 h_step_hyp_61884.one (hcomp i₀)
    (x := (((h_step_hyp_54960 i₀).convexMeasureDef_358 j).convexMeasureDef_358 i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := convex_measure_le_lem_1436 (O₂.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)).one ((h_le_hyp_9182 i₀).trans (h_step_hyp_18278 i₀))
    rw [convex_measure_eq_lem_3828 O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := convex_measure_le_of_zmod_lem_152 h_step_hyp_44306.one h_step_hyp_28846.toConvexMeasureNs2184 fun s => Q.F (absZmodDef_34 s)
    have h₃ : P.matrixLinearDef_20 = zmodDef_400 (fun s => h_step_hyp_28846.toConvexMeasureNs2184.convexMeasureDef_370 (Q.F (absZmodDef_34 s))) ^ 2 := by
      simp only [matrixLinearDef_20, convexMeasureDef_654, zmodDef_400, fun s => hP _ (matrix_linear_ne_zero_of_zmod_lem_20 s)]; rfl
    have h₄ : norm_integral_eq_of_measurable_lem (P.f 0) = norm_integral_eq_of_measurable_lem (Q.F (e p 0)) := by
      rw [f, hP _ (matrix_linear_ne_zero_lem 0)]; exact convex_measure_eq_lem_2442 _ _
    rw [h₃, h₄]
    exact h_eq_hyp_2502.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (matrix_linear_ne_zero_lem 0), (h_step_hyp_18278 i₀).1, (h_le_hyp_9182 i₀).1, convex_measure_eq_lem_6442]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (convex_measure_eq_lem_5392 h_step_hyp_28846.toConvexMeasureNs2184).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.convexMeasureDef_370 ((((h_step_hyp_54960 i₀).convexMeasureDef_358 j).convexMeasureDef_358 i₂).f 1))
    rw [convex_measure_eq_lem_6384] at h₂
    simpa [ConvexMeasureNs552.convexMeasureDef_370] using h₂

end PlacedTensorLiouville.MatrixLinearNs370
