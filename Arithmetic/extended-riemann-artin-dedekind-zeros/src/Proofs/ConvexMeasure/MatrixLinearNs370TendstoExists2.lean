module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs860Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart11
public import Proofs.TensorLiouville.MatrixLinearNs370UltraTensorLiouvilleLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs818ConvexMeasureEqPart5
import Proofs.ConvexMeasure.ConvexMeasureNs1600Measurable14Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34 ConvexMeasureNs818 ConvexMeasureNs1874
private theorem tendsto_exists_lem_2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
theorem tensor_liouville_exists_lem_104 (S : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) {X : ConvexMeasureNs34 S.src.a} {X' : ConvexMeasureNs34 S.tgt.a}
    (hX : S.d.CoreArithmeticNs3616 X X')
    (z : S.tgt.M.F) (hz : FilteredRingGrading.WittSubspacePointsNs4 X'.V X'.V' z) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext S T) (Φ : TensorLiouvilleUltraNs (X.convexMeasureDef_358 E.i) 0) (Ψ : TensorLiouvilleUltraNs (X.convexMeasureDef_358 E.i).det_sum_exists_lem 0),
      Φ.CoreArithmeticNs3170 E.i ∧ tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (T.src.a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) (E.i'.convexMeasureDef_370 z) ≤
        tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 Φ.sig) (E.i'.convexMeasureDef_370 z) := by
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    convex_measure_exists_lem_348 S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨h_eq_hyp_2958, hΦ⟩, -, hpos, h_step_hyp_20834⟩ := TensorLiouvilleUltraNs.tendsto_eq_lem_416 E tendsto_exists_lem_2 Φ
  obtain ⟨h_step_hyp_19362, -, ⟨h_step_hyp_25550, hΨ⟩, -⟩ := TensorLiouvilleUltraNs.tendsto_eq_lem_416 (E.tensor_liouville_le_lem_2 (tau_2 p)) tendsto_exists_lem_2 Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← convex_measure_eq_lem_4028]
  refine ⟨h_step_hyp_19362, ⟨fun Z => hpos Z (pos · Z), fun Y => h_step_hyp_20834 Y (var · Y)⟩, ?_⟩
  have absDef_436 : CoreArithmeticNs236 (hyperfilter ℕ) fun n => S.src.a.convexMeasureDef_370 (primeDef_232 p 0 1) (Ψ n).sig :=
    h_step_hyp_25550.convex_measure_ne_zero_lem_122 fun n => ConvexMeasureNs826.convex_measure_eq_lem_1608 _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, CoreArithmeticNs236 (hyperfilter ℕ) x →
      Tendsto (fun n => tensorLiouvilleDef_126 (S.d.convexMeasureDef_370 (x n)) z) (hyperfilter ℕ)
        (𝓝 (tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (E.U.lim x)) (E.i'.convexMeasureDef_370 z))) :=
    fun hx => by
      rw [E.tensor_liouville_eq_lem_362 hx, E.tensor_liouville_eq_lem_164]
      exact E.U'.tendsto_eq_lem_540 (fun _ => S.tgt.one) (hx.convex_measure_ne_zero_lem_122 fun n => convex_measure_le_lem_2300 _ _) (CoreArithmeticNs236.const z)
  have L := (lim absDef_436).sub tendsto_exists_lem_2
  rw [sub_zero, ← E.tensor_liouville_eq_lem_812 _ h_step_hyp_25550] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim h_eq_hyp_2958) le
namespace ConvexMeasureNs860
variable (σ : ConvexMeasureNs860 K p)
theorem tensor_liouville_eq_lem_248 {Y γ} (h : σ.ConvexMeasureNs74 Y γ) : Y.S ^ 2 = γ.integralDef_32 σ.B.m := by
  have hc : ∀ i k, ConvexMeasureNs92 (![Y, σ.X] i) (![Y, σ.X] k) := by
    simp [Fin.forall_fin_two, h.compat, h.compat.symm, ConvexMeasureNs34.matrix_linear_eq_lem_12230]
  choose Φ _ _ abs_le_lem_984 _ using fun n : ℕ =>
    convex_measure_exists_lem_192 σ.S.src.one ![Y, σ.X] hc 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := TensorLiouvilleUltraNs.tendsto_eq_lem_416 E tendsto_exists_lem_2 Φ
  have sq := (σ.push E.toExt).matrix_linear_lt_lem_12 (h.push E.toExt) Φ' (hK σ.X (abs_le_lem_984 · 1) 2 le_rfl)
  rwa [convex_measure_eq_lem_312 σ.S.src.one, ConvexMeasureNs1978.convex_measure_eq_lem_5440] at sq
private theorem tensor_liouville_eq_lem_72 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) (Φ : TensorLiouvilleUltraNs (l • σ.X) 0)
    (Ψ : TensorLiouvilleUltraNs (l • σ.det_sum_exists_lem.X) 0)
    (h : tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 (σ.S.src.a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig))
        (σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0) ≤
      tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 Φ.sig) (σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0)) :
    σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486 = σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0 := by
  obtain ⟨n1, -, -, h_le_hyp_1992, core_arithmetic_eq_of_tendsto_lem⟩ := σ.convex_measure_prop_lem_290 hl Φ
  obtain ⟨-, -, -, h_step_hyp_61072, h_step_hyp_53006⟩ := σ.det_sum_exists_lem.convex_measure_prop_lem_290 (by simpa using hl) Ψ
  set γ := ConvexMeasureNs884.const (p := p) l
  have tensorPower := convex_measure_eq_zero_lem_868 σ.B γ.primeDef_106 γ.primePrimeDef_36 zero_ne_one
  have core_arithmetic_exists_lem_920 : σ.det_sum_exists_lem.B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 1 = σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 1 := by
    simp only [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.convex_measure_eq_lem_6312, convex_measure_eq_lem_1302, convex_measure_eq_lem_6280]
    exact convex_measure_eq_lem_5090 _ _
  have e1 := (σ.B.convex_measure_eq_lem_3202 γ.primePrimeDef_36 γ.primeDef_106 1).convex_measure_le_lem_3684 (ConvexMeasureNs724.core_arithmetic_eq_of_matrix_lem_476 (fun δ => core_arithmetic_eq_of_tendsto_lem δ 1 le_rfl) _ _).1
    (tensorPower.core_arithmetic_eq_of_matrix_lem_476 _ _).1
  rw [← h_le_hyp_1992, (tensorPower.core_arithmetic_eq_of_matrix_lem_476 _ _).2, add_zero] at e1
  rw [ConvexMeasureNs552.convex_measure_eq_lem_6662] at h
  change tensorLiouvilleDef_126 (σ.S.tgt.a.convexMeasureDef_370 _ (σ.det_sum_exists_lem.S.d.convexMeasureDef_370 Ψ.sig)) _ ≤ _ at h
  rw [h_step_hyp_61072, core_arithmetic_exists_lem_920, convex_measure_eq_lem_1886, convex_measure_eq_lem_1376] at h
  refine convex_measure_eq_lem_4748 (le_of_eq ?_) ?_
  · rw [ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, n1, σ.tensor_liouville_eq_lem_248 (σ.convex_measure_eq_lem_6258 l), ← σ.B.convex_measure_lt_lem_82 σ.S.tgt.one γ 0,
      ConvexMeasureNs1978.integral_eq_lem_134, ConvexMeasureNs1978.integral_eq_lem_134]
    congr 1
    ext
    ring
  · rw [convex_measure_eq_lem_500, ← e1, convex_measure_eq_lem_500]
    refine le_trans ?_ h
    rw [convex_measure_eq_lem_500]
    refine le_trans (le_of_eq ?_) (convex_measure_le_lem_3684 _ _ _)
    rw [convex_measure_eq_zero_lem_266, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← convex_measure_eq_lem_1376, convex_measure_eq_lem_7042, convex_measure_eq_lem_500, ← core_arithmetic_exists_lem_920]
    exact (ConvexMeasureNs724.core_arithmetic_eq_of_matrix_lem_476 (B := σ.det_sum_exists_lem.B) (fun δ => h_step_hyp_53006 δ 1 le_rfl) _ _).2
theorem tensor_liouville_exists_lem_66 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (Φ : TensorLiouvilleUltraNs ((l • σ.X).convexMeasureDef_358 E.i) 0), Φ.CoreArithmeticNs3170 E.i ∧
      T.d.convexMeasureDef_370 Φ.matrixLinearDef_486 = (σ.push E).B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0 := by
  set γ := ConvexMeasureNs884.const (p := p) l
  have hc := fun δ => (σ.B.convex_measure_eq_lem_100 δ γ).congr ⟨rfl, rfl⟩ (σ.B.convex_measure_mem_lem_398 l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := tensor_liouville_exists_lem_104 σ.S (σ.matrix_linear_le_lem_378.smul l) (σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 0)
    ((l • σ.X').matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_6714
      (by simpa [absZmodDef_34, ConvexMeasureNs34.f] using ((hc γ.primeDef_106).matrix_linear_prop_lem_852 (0 : ZMod p)).2.1)
      ((hc γ.primePrimeDef_36).matrix_linear_prop_lem_852 OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := convex_measure_eq_lem_1894 (convex_measure_eq_lem_7336 E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    convex_measure_eq_lem_1894 ((congrArg ConvexMeasureNs34.det_sum_exists_lem (convex_measure_eq_lem_7336 E.i l σ.X)).trans (convex_measure_eq_lem_4168 l _)) Ψ
  have core_arithmetic_eq_of_matrix_lem_476 : (σ.push E).B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 0 = E.i'.convexMeasureDef_370 (σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 0) := by
    rw [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.convex_measure_eq_lem_3480, ConvexMeasureNs1978.convex_measure_eq_lem_3480]
    exact (convex_measure_eq_lem_1150 _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).tensor_liouville_eq_lem_72 (by simpa using hl) Φ₁ Ψ₁ (by rw [s₁, s₂, core_arithmetic_eq_of_matrix_lem_476]; exact le)
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.ConvexMeasureNs74 G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, ConvexMeasureNs1172 (l • σ.X) (ε • G) Y₁ ∧ ConvexMeasureNs1172 (ε • G) Y₂ (l • σ.X) ∧
      σ.ConvexMeasureNs74 Y₁ ((ConvexMeasureNs884.const l).add (γ.smul ε)) ∧ σ.ConvexMeasureNs74 Y₂ ((ConvexMeasureNs884.const l).convexMeasureDef_20 (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := ConvexMeasureNs1600.witt_subspace_exists_lem_6 γ
  filter_upwards [nhdsWithin_le_nhds
    (((show Continuous fun ε : ℝ≥0 => ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds hl))] with ε hε
  have hX := (σ.convex_measure_eq_lem_6258 l).compat.symm
  have hG' : ConvexMeasureNs92 (ε • G) σ.X := by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.compat.symm.smul ε 1
  have hc := h.compat.smul l ε
  have cG : σ.S.d.CoreArithmeticNs3616 (ε • G) (σ.B.convex_measure_ne_zero_lem_166 (γ.smul ε)) := by
    have e := σ.B.smul ε γ (γ.smul ε) fun _ => rfl
    exact (h.matrix_linear_le_lem_378.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
  have h_le_hyp_14570 := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
  obtain ⟨Y₂, h_eq_hyp_428⟩ :=
    (hG.smul ε).trans (by rw [ConvexMeasureNs34.convex_measure_eq_lem_70]; exact ConvexMeasureNs34.convex_measure_eq_lem_1682 σ.X h_le_hyp_14570) hc.symm
  refine ⟨_, Y₂, convex_measure_eq_lem_3594 hc, h_eq_hyp_428, ⟨((convex_measure_eq_lem_3594 hc).convex_measure_eq_lem_100 hX hG').symm, ?_⟩,
    ⟨(h_eq_hyp_428.convex_measure_eq_lem_5748 hG' hX).symm, ?_⟩⟩
  · exact (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378.core_arithmetic_prop_lem_8 cG (convex_measure_eq_lem_3594 hc) (σ.B.add _ _ _ fun _ => rfl)
  · exact cG.convex_measure_eq_lem_10 (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378 h_eq_hyp_428 (σ.B.convex_measure_prop_lem_230 fun μ hμ => (add_tsub_cancel_of_le
    ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)
theorem tensor_liouville_prop_lem_30 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) {G γ} (h : σ.ConvexMeasureNs74 G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : ConvexMeasureNs826.{0} K} {a' : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (i : ConvexMeasureNs142 σ.S.src.a a')
    (Φ : TensorLiouvilleUltraNs ((l • σ.X).convexMeasureDef_358 i) 0) (hΦ : Φ.CoreArithmeticNs3170 i) :
    Φ.ConvexMeasureNs1696 (G.convexMeasureDef_358 i) 0 := by
  have hN : N.mass_2 = 1 := (convex_measure_eq_lem_6134 i.core_arithmetic_le_of_poly_lem_2.toConvexMeasureNs2184).trans σ.S.src.one
  have hc : ConvexMeasureNs92 (G.convexMeasureDef_358 i) ((l • σ.X).convexMeasureDef_358 i) :=
    (convex_measure_iff_lem_234 i).2 (by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * defect ((G.convexMeasureDef_358 i).f 0) ((G.convexMeasureDef_358 i).h 0) Φ.H₀ ≤ 0 := by
    refine convex_measure_le_of_tendsto_lem_12 (D := 4 * ((p + 1) * norm_integral_eq_of_measurable_lem ((G.convexMeasureDef_358 i).f 0)) ^ 2)
      (convex_measure_prop_lem_1100 σ.B.m σ.B.supp hl γ) ?_
    filter_upwards [σ.polynomial_rings_prop_of_mvpoly_poly_lem_470 hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have b := convex_measure_le_lem_2730 hN (convex_measure_eq_lem_7190 s₁ i) (convex_measure_eq_lem_7190 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [convex_measure_eq_lem_312 σ.S.src.one, convex_measure_eq_lem_312 σ.S.src.one, convex_measure_eq_lem_312 σ.S.src.one, σ.tensor_liouville_eq_lem_248 h₁, σ.tensor_liouville_eq_lem_248 h₂,
      σ.tensor_liouville_eq_lem_248 (σ.convex_measure_eq_lem_6258 l), convex_measure_eq_lem_7336 i ε G, defect, ConvexMeasureNs34.f, ConvexMeasureNs34.h, convex_measure_eq_lem_4114, convex_measure_eq_lem_880,
      convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_6884] at b
    rw [defect, ConvexMeasureNs34.f, ConvexMeasureNs34.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := convex_measure_lt_lem_320 hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := zmod_eq_lem_1026 hc (by rw [(convex_measure_eq_lem_2186 G i).1]; exact hΦ.1 G.V)
    (by rw [(convex_measure_eq_lem_2186 G i).2]; exact hΦ.1 G.V')
  have o := core_arithmetic_eq_lem_16966 (G.convexMeasureDef_358 i) 0
  have h1 :=
    convex_measure_eq_lem_4304 ((o.polynomial_rings_iff_lem_330 _).2 (le_antisymm (o.convex_measure_iff_lem_230 _) (by rw [defect] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact convex_measure_le_lem_2778 h1
  · exact convex_measure_le_lem_2778 h2
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs370
