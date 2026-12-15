module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs860
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart3
public import Proofs.TensorLiouville.MatrixLinearNs370UltraTensorLiouvilleLe
import Proofs.ConvexMeasure.ConvexMeasureNs818ConvexMeasureEqPart3
import Proofs.ConvexMeasure.ConvexMeasureNs1600Measurable14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34 ConvexMeasureNs818 ConvexMeasureNs1874
theorem tensor_liouville_exists_lem_104 (S : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) {X : ConvexMeasureNs34 S.src.a} {X' : ConvexMeasureNs34 S.tgt.a} (hX : S.d.CoreArithmeticNs3616 X X')
    (z : S.tgt.M.F) (hz : FilteredRingGrading.WittSubspacePointsNs4 X'.V X'.V' z) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext S T) (Φ : TensorLiouvilleUltraNs (X.convexMeasureDef_358 E.i) 0) (Ψ : TensorLiouvilleUltraNs (X.convexMeasureDef_358 E.i).det_sum_exists_lem 0), Φ.CoreArithmeticNs3170 E.i ∧
      tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (T.src.a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) (E.i'.convexMeasureDef_370 z) ≤ tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 Φ.sig) (E.i'.convexMeasureDef_370 z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    convex_measure_exists_lem_348 S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨h_eq_hyp_2958, val_fld_2292⟩, -, pos', var'⟩ := TensorLiouvilleUltraNs.tendsto_eq_lem_416 E hε Φ
  obtain ⟨Ψ₁, -, ⟨h_step_hyp_25550, h_eq_hyp_3796⟩, -⟩ := TensorLiouvilleUltraNs.tendsto_eq_lem_416 (E.tensor_liouville_le_lem_2 (tau_2 p)) (X := X.det_sum_exists_lem) hε Ψ
  obtain ⟨h_step_hyp_19362, h_step_hyp_46808, -⟩ := convex_measure_eq_lem_1894 (convex_measure_eq_lem_4028 E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', h_step_hyp_19362, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have h_step_hyp_39956 : CoreArithmeticNs236 (Ultrafilter.of atTop) fun n => S.src.a.convexMeasureDef_370 (primeDef_232 p 0 1) (Ψ n).sig :=
    h_step_hyp_25550.convex_measure_ne_zero_lem_122 fun n => by rw [ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs826.matrix_linear_prop_lem_2170, FilteredRingGrading.convex_measure_eq_lem_2496]
  have lim : ∀ {x : ℕ → S.src.M.F}, CoreArithmeticNs236 (Ultrafilter.of atTop) x → Tendsto (fun n => tensorLiouvilleDef_126 (S.d.convexMeasureDef_370 (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (E.U.lim x)) (E.i'.convexMeasureDef_370 z))) := fun hx => by
    rw [E.tensor_liouville_eq_lem_362 hx, E.tensor_liouville_eq_lem_164]
    exact E.U'.tendsto_eq_lem_540 (fun _ => S.tgt.one) (hx.convex_measure_ne_zero_lem_122 fun n => convex_measure_le_lem_2300 _ _) (CoreArithmeticNs236.const z)
  have h := le_of_tendsto_of_tendsto' ((lim h_step_hyp_39956).sub hε) (lim h_eq_hyp_2958) le
  rwa [sub_zero, ← E.tensor_liouville_eq_lem_812 _ h_step_hyp_25550, ← val_fld_2292, ← show h_step_hyp_19362.sig = E.U.lim _ from h_step_hyp_46808.trans h_eq_hyp_3796] at h
namespace ConvexMeasureNs860
variable (σ : ConvexMeasureNs860 K p)
theorem tensor_liouville_eq_lem_248 {Y γ} (h : σ.ConvexMeasureNs74 Y γ) : Y.S ^ 2 = γ.integralDef_32 σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := tensor_liouville_exists_lem_104 σ.S h.matrix_linear_le_lem_378 0
    (((σ.B.convex_measure_ne_zero_lem_166 γ).matrix_linear_ne_zero_lem_712.polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_578, add_zero]))
  have h₁ := (σ.push E).matrix_linear_lt_lem_12 (h.push E) Φ
    (convex_measure_le_lem_2778 (convex_measure_lt_lem_320 (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [convex_measure_eq_lem_312 σ.S.src.one, ConvexMeasureNs1978.convex_measure_eq_lem_5440] at h₁
private theorem tensor_liouville_eq_lem_72 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) (Φ : TensorLiouvilleUltraNs (l • σ.X) 0) (Ψ : TensorLiouvilleUltraNs (l • σ.det_sum_exists_lem.X) 0)
    (h : tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 (σ.S.src.a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) (σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0) ≤
      tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 Φ.sig) (σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0)) :
    σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486 = σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0 := by
  set γ : ConvexMeasureNs884 (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.convex_measure_prop_lem_290 hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.det_sum_exists_lem.convex_measure_prop_lem_290 (by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_4786]) Ψ
  have flip : ∀ δ δ', σ.det_sum_exists_lem.B.core_arithmetic_eq_of_matrix_lem_476 δ δ' 1 = σ.B.core_arithmetic_eq_of_matrix_lem_476 δ' δ 1 := fun δ δ' => by
    rw [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.convex_measure_eq_lem_6312, ConvexMeasureNs1978.convex_measure_eq_lem_6312, convex_measure_eq_lem_1302, convex_measure_eq_lem_6280, convex_measure_eq_lem_5090, ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476]
  have h₁ : tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 Ψ.matrixLinearDef_486) (σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 1) = 0 :=
    flip _ _ ▸ (ConvexMeasureNs724.core_arithmetic_eq_of_matrix_lem_476 (fun δ => k₂ δ 1 le_rfl) γ.primePrimeDef_36 γ.primeDef_106).2
  have h₂ : norm_integral_eq_of_measurable_lem (σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 0) ^ 2 ≤
      tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 (σ.S.src.a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.sig)) (σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 0) := by
    rw [σ.S.d.convex_measure_eq_lem_6662, ← convex_measure_eq_lem_1376, convex_measure_eq_lem_7042, convex_measure_eq_lem_5768, show σ.S.d.convexMeasureDef_370 Ψ.sig = _ from e₂, flip, convex_measure_eq_lem_500, ← convex_measure_eq_zero_lem_266]
    exact (zero_add _).ge.trans ((add_le_add_left ((convex_measure_eq_lem_500 _ _).trans h₁).ge _).trans (convex_measure_le_lem_3684 _ _ _))
  obtain ⟨k₃, h₃⟩ := (convex_measure_eq_zero_lem_868 σ.B γ.primeDef_106 γ.primePrimeDef_36 zero_ne_one).core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106
  rw [e₁, convex_measure_eq_lem_500 (_ ⊞₂ _), (σ.B.convex_measure_eq_lem_3202 _ _ 1).convex_measure_le_lem_3684 (ConvexMeasureNs724.core_arithmetic_eq_of_matrix_lem_476 (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    convex_measure_eq_lem_500 _ (σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486)] at h
  refine convex_measure_eq_lem_4748 (le_of_eq ?_) (h₂.trans h)
  rw [ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, n₁, σ.tensor_liouville_eq_lem_248 (σ.convex_measure_eq_lem_6258 l), ← (σ.B.convex_measure_eq_lem_3202 _ _ 0).witt_subspace_eq_of_matrix_zmod_lem,
    σ.B.convex_measure_lt_lem_82 σ.S.tgt.one]
theorem tensor_liouville_exists_lem_66 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (Φ : TensorLiouvilleUltraNs ((l • σ.X).convexMeasureDef_358 E.i) 0), Φ.CoreArithmeticNs3170 E.i ∧
      T.d.convexMeasureDef_370 Φ.matrixLinearDef_486 = (σ.push E).B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0 := by
  set γ : ConvexMeasureNs884 (p := p) := .const l
  have keep := fun δ => (σ.B.convex_measure_eq_lem_100 δ γ).matrix_linear_prop_lem_852
  have hz : FilteredRingGrading.WittSubspacePointsNs4 (σ.B.convex_measure_ne_zero_lem_166 γ).V (σ.B.convex_measure_ne_zero_lem_166 γ).V' (σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 0) := (σ.B.convex_measure_ne_zero_lem_166 γ).matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_6714
    (by simpa only [ConvexMeasureNs1600.zmod_eq_lem_100] using (keep γ.primeDef_106 (0 : ZMod p)).2.1) (keep γ.primePrimeDef_36 OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := tensor_liouville_exists_lem_104 σ.S (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378 _ hz
  obtain ⟨Φ', h_mvpoly_poly_hyp_56, h_step_hyp_33662⟩ := convex_measure_eq_lem_1894 (convex_measure_eq_lem_7336 E.i l σ.X) Φ
  obtain ⟨h_step_hyp_19362, h_eq_hyp_6174, -⟩ := convex_measure_eq_lem_1894 ((congrArg ConvexMeasureNs34.det_sum_exists_lem (convex_measure_eq_lem_7336 E.i l σ.X)).trans (convex_measure_eq_lem_4168 l _)) Ψ
  have core_arithmetic_eq_of_matrix_lem_476 : (σ.push E).B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 0 = E.i'.convexMeasureDef_370 (σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primeDef_106 γ.primePrimeDef_36 0) := by
    rw [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.convex_measure_eq_lem_3480, ConvexMeasureNs1978.convex_measure_eq_lem_3480]
    exact (convex_measure_eq_lem_1150 _ _ _ _).symm
  refine ⟨T, E, Φ, good, h_step_hyp_33662 ▸ (σ.push E).tensor_liouville_eq_lem_72 (by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_5440]) Φ' h_step_hyp_19362 ?_⟩
  rwa [core_arithmetic_eq_of_matrix_lem_476, h_mvpoly_poly_hyp_56, h_eq_hyp_6174]
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.ConvexMeasureNs74 G γ) {C : ℝ≥0} (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, ConvexMeasureNs1172 (l • σ.X) (ε • G) Y₁ ∧ ConvexMeasureNs1172 (ε • G) Y₂ (l • σ.X) ∧
      σ.ConvexMeasureNs74 Y₁ ((ConvexMeasureNs884.const l).add (γ.smul ε)) ∧ σ.ConvexMeasureNs74 Y₂ ((ConvexMeasureNs884.const l).convexMeasureDef_20 (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := ConvexMeasureNs1600.witt_subspace_exists_lem_6 γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : ConvexMeasureNs92 (ε • G) σ.X := by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.compat.symm.smul ε 1
  have mvpoly_poly_coeff_le_lem_128 := (σ.convex_measure_eq_lem_6258 l).compat.symm
  have c := h.compat.smul l ε
  have h_step_hyp_23338 : σ.S.d.CoreArithmeticNs3616 (ε • G) (σ.B.convex_measure_ne_zero_lem_166 (γ.smul ε)) := (h.matrix_linear_le_lem_378.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [ConvexMeasureNs34.convex_measure_eq_lem_70] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (convex_measure_eq_lem_1682 σ.X h₁) c.symm
  exact ⟨_, Y₂, convex_measure_eq_lem_3594 c, s₂, ⟨((convex_measure_eq_lem_3594 c).convex_measure_eq_lem_100 mvpoly_poly_coeff_le_lem_128 cG).symm,
      (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378.core_arithmetic_prop_lem_8 h_step_hyp_23338 (convex_measure_eq_lem_3594 c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.convex_measure_eq_lem_5748 cG mvpoly_poly_coeff_le_lem_128).symm,
    h_step_hyp_23338.convex_measure_eq_lem_10 (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378 s₂ (ConvexMeasureNs1600.convex_measure_prop_lem_522 σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem tensor_liouville_prop_lem_30 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) {G γ} (h : σ.ConvexMeasureNs74 G γ) {C : ℝ≥0} (hG : Le G (C • σ.X))
    {N : ConvexMeasureNs826.{0} K} {a' : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (i : ConvexMeasureNs142 σ.S.src.a a') (Φ : TensorLiouvilleUltraNs ((l • σ.X).convexMeasureDef_358 i) 0) (hΦ : Φ.CoreArithmeticNs3170 i) :
    Φ.ConvexMeasureNs1696 (G.convexMeasureDef_358 i) 0 := by
  have := σ.B.fin
  have hN : N.mass_2 = 1 := (convex_measure_eq_lem_6134 i.core_arithmetic_le_of_poly_lem_2.toConvexMeasureNs2184).trans σ.S.src.one
  have c : ConvexMeasureNs92 (G.convexMeasureDef_358 i) ((l • σ.X).convexMeasureDef_358 i) :=
    (convex_measure_iff_lem_234 i).2 (by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.compat.symm.smul 1 l)
  have h₀ : defect ((G.convexMeasureDef_358 i).f 0) ((G.convexMeasureDef_358 i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (convex_measure_le_of_tendsto_lem_12 (D := 4 * ((p + 1) * norm_integral_eq_of_measurable_lem ((G.convexMeasureDef_358 i).f 0)) ^ 2)
      (convex_measure_prop_lem_1100 σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.polynomial_rings_prop_of_mvpoly_poly_lem_470 hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := convex_measure_le_lem_2730 hN (convex_measure_eq_lem_7190 s₁ i) (convex_measure_eq_lem_7190 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [convex_measure_eq_lem_312 σ.S.src.one, convex_measure_eq_lem_312 σ.S.src.one, convex_measure_eq_lem_312 σ.S.src.one, σ.tensor_liouville_eq_lem_248 h₁, σ.tensor_liouville_eq_lem_248 h₂, σ.tensor_liouville_eq_lem_248 (σ.convex_measure_eq_lem_6258 l),
      convex_measure_eq_lem_7336 i ε, defect, f, ConvexMeasureNs34.h, convex_measure_eq_lem_4114, convex_measure_eq_lem_880, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_6884] at le
    rw [defect]
    linarith
  have hV : FilteredRingGrading.WittSubspacePointsNs4 (G.convexMeasureDef_358 i).V (G.convexMeasureDef_358 i).V' Φ.H₀ :=
    zmod_eq_lem_1026 c ((convex_measure_eq_lem_2186 G i).1 ▸ hΦ.1 _) ((convex_measure_eq_lem_2186 G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact convex_measure_le_lem_2778 (convex_measure_eq_lem_4304 ((core_arithmetic_eq_lem_16966 _ 0).matrix_linear_prop_lem_2440 (neg_nonpos.1 h₀)) hV)
  · exact convex_measure_le_lem_2778 (convex_measure_lt_lem_320 c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs370
