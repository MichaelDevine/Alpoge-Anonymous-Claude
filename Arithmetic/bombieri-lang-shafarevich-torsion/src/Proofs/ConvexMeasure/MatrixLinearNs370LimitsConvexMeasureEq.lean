module

public import Proofs.ConvexMeasure.MatrixLinearNs370Lift
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableSuppEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace MatrixLinearNs1332
variable [W.IsDense] {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
  {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L)
include hγ hL
theorem convex_measure_eq_lem_3852 (c : ℝ≥0) : matrix_linear_le_lem_12 D η l j (c * ϱ) (c • γ) L = c • matrix_linear_le_lem_12 D η l j ϱ γ L := by
  have convex_measure_ne_zero_lem_166 := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, ← (sum_integral_mem_of_zmod_lem_6 convex_measure_ne_zero_lem_166 convex_measure_ne_zero_lem_166 c hL).2.1]
  congr 1
  funext i μ
  simp only [IsConvexMeasureEqZeroPred18, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem integral_lt_lem_6 : matrix_linear_le_lem_12 D η l j (ϱ + h_step_hyp_29182) (γ + γ') L = matrix_linear_le_lem_12 D η l j ϱ γ L ⊞₂ matrix_linear_le_lem_12 D η l j h_step_hyp_29182 γ' L := by
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, matrix_linear_le_lem_12, ← (sum_integral_mem_of_zmod_lem_6 (convex_measure_eq_lem_7244 hγ) (convex_measure_eq_lem_7244 hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [IsConvexMeasureEqZeroPred18, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem integral_eq_lem_270 (h : ConvexMeasureNs1122 p η l) :
    dist (matrix_linear_le_lem_12 D η l j ϱ γ L) (matrix_linear_le_lem_12 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂zmodDef_38 p := by
  have m := D.log_eq_zero_lem_28
  rw [D.convex_measure_eq_lem_2316 (by have := h.val_fld_5902; omega)] at m
  have := m.1
  rw [hγ.integral_eq_lem_212 m.2.1 hγ', abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, integral_eq_of_zmod_lem_4 h hγ hγ hL, integral_eq_of_zmod_lem_4 h hγ' hγ' hL,
    integral_eq_of_zmod_lem_4 h hγ hγ' hL]
  ring
end MatrixLinearNs1332

private theorem integral_eq_zero_lem_28 {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_prop_lem_20 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [CoreArithmeticNs3666 X]
private theorem tendsto_eq_lem_540 (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => tensorLiouvilleDef_126 (x n) b) atTop (𝓝 (tensorLiouvilleDef_126 a b)) := by
  simpa only [Function.comp_def] using (cont_eq_lem_206.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem tendsto_eq_lem_238 [CoreArithmeticNs176 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (convex_measure_le_of_cont_lem_2.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem convex_measure_prop_of_tendsto_lem_12 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, MatrixLinearExpansionNs Ξ (x n) (y n)) : MatrixLinearExpansionNs Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (convex_measure_le_lem_3508 _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := convex_measure_le_lem_1928 Ξ a (x n) b
    have h₂ := convex_measure_le_lem_1928 Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [convex_measure_le_lem_3152 Ξ a (x n), convex_measure_le_lem_3152 Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace ConvexMeasureNs1798
open MatrixLinearNs580 hiding convex_measure_eq_lem_3852
open MatrixLinearNs1332
variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem convex_measure_prop_lem_1486 : O.Lift 1 0 (G.up (j + 1)) where
  convex_measure_ne_zero_lem_166 := ConvexMeasureNs1140.const 0
  convex_measure_eq_lem_1910 := (hG.zmod_lt_lem_36 h j.le_succ).1
  le := by simpa using (hG.zmod_lt_lem_36 h j.le_succ).2.2.1
  prop_fld_1324 L hL := by simpa using convex_measure_eq_of_zmod_lem_604 h hG hL
  matrixLinearDef_1292 := by rw [O.Z.integral_ne_zero_lem_4 (by simp), one_smul, convex_measure_eq_lem_2852]
  sum_ne_zero_of_abs_lem L hL := (hG.convex_measure_prop_lem_672 h hL).2
theorem convex_measure_prop_lem_18 : O.Lift 1 1 (convexMeasureDef_394 G) where
  convex_measure_ne_zero_lem_166 := ConvexMeasureNs1140.const 1
  convex_measure_eq_lem_1910 := hG.convex_measure_eq_lem_4822 h
  le := by simpa using hG.zmod_eq_lem_384 h
  prop_fld_1324 L hL := by simpa using (hG.convex_measure_prop_lem_636 h hL).1
  matrixLinearDef_1292 := by rw [O.submodule_zmod_eventually_lem_2 h hG (matrix_linear_ne_zero_lem_162 0), zmod_eq_lem_800, one_smul]
  sum_ne_zero_of_abs_lem L hL := (hG.convex_measure_prop_lem_672 h hL).1
variable {O} {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ConvexMeasureNs1340 W (j + 1)}
theorem Lift.convex_measure_eq_lem_4662 (hq : O.Lift ϱ γ q) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    O.matrixLinearDef_1292 (q (artinGaloisDef_1418 a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (zmodZmodDef_66 a) := by
  obtain ⟨g, rfl⟩ := matrix_linear_eq_lem_1358 ha
  have move : ∀ {x : ConvexMeasureNs1340 W (j + 1)}, Eqv x → O.T.b.convexMeasureDef_370 g (O.matrixLinearDef_1292 (x (artinGaloisDef_1418 (convexMeasureDef_40 0)))) = O.matrixLinearDef_1292 (x (artinGaloisDef_1418 (matrix_linear_exists_lem g 0))) :=
    fun hx => by rw [O.T.tendsto_eq_lem_162, convex_measure_eq_lem_3716, hx.matrix_linear_eq_lem_5400 g (matrix_linear_ne_zero_lem_162 0)]
  rw [← move hq.convex_measure_eq_lem_1910.eqv, hq.matrixLinearDef_1292, ← O.core_arithmetic_eq_lem_21950 h hG hq.convex_measure_ne_zero_lem_166 g (matrix_linear_ne_zero_lem_162 0), zmod_eq_lem_800, G',  G',
    ← move (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910.eqv, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_1150, convex_measure_eq_zero_lem_1064]
  rfl
theorem Lift.integral_eq_lem_192 (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs606 G g (Finsupp.single i ϱ) (q (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) :=
  matrix_linear_prop_lem_2054 h hG g i hq.convex_measure_eq_lem_1910.eqv hq.le hq.prop_fld_1324
theorem Lift.integral_eq_lem_164 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') {L} (hL : MatrixLinearNs1134 L) :
    tensorLiouvilleDef_126 (q L) (q' L) = ϱ * h_step_hyp_29182 * (j * absDef_16 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂zmodDef_38 p := by
  have d := matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) 0
  rw [hq.convex_measure_eq_lem_1910.eqv.integral_eq_lem_164 hq'.convex_measure_eq_lem_1910.eqv (submodule_zmod_eq_lem_20 d) hL, ← O.convex_measure_eq_lem_7314 h hG (hq.integral_eq_lem_192 h hG 1 0).convex_measure_mem_lem_12 (hq'.integral_eq_lem_192 h hG 1 0).convex_measure_mem_lem_12,
    hq.convex_measure_eq_lem_4662 h hG d, hq'.convex_measure_eq_lem_4662 h hG d,
    (O.convex_measure_eq_lem_7658 h hG (O.abs_eq_lem_1128 h hG 1 hq.convex_measure_ne_zero_lem_166 d) (O.abs_eq_lem_1128 h hG 1 hq'.convex_measure_ne_zero_lem_166 d) _ _).1,
    O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 d, O.schemes_curves_eq_lem_2 h hG]
theorem Lift.convex_measure_eq_lem_124 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : MatrixLinearNs1134 L) :
    dist (q L) (q' L) = dist (matrix_linear_le_lem_12 D η l j ϱ γ L) (matrix_linear_le_lem_12 D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266,
    hq.integral_eq_lem_164 h hG hq hL, hq'.integral_eq_lem_164 h hG hq' hL, hq.integral_eq_lem_164 h hG hq' hL, integral_eq_of_zmod_lem_4 h hq.convex_measure_ne_zero_lem_166 hq.convex_measure_ne_zero_lem_166 hL,
    integral_eq_of_zmod_lem_4 h hq'.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL, integral_eq_of_zmod_lem_4 h hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL]
theorem Lift.convex_measure_mem_lem_14 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[zmodDef_38 p] γ') {L} (hL : MatrixLinearNs1134 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.convex_measure_eq_lem_124 h hG hq' hL, ← sq_eq_zero_iff, integral_eq_lem_270 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL h,
    integral_eq_zero_lem_28 e]
theorem Lift.tensor_liouville_prop_lem_2 (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : MatrixLinearNs1134 L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : towerBound → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.convex_measure_eq_lem_1910.eqv.comp (convex_measure_eq_lem_4216 _)
  have d := matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) 0
  obtain ⟨σ, rfl⟩ := (submodule_zmod_eq_lem_20 d).conj hL
  refine (eqv σ _ (submodule_zmod_eq_lem_20 d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.convex_measure_eq_lem_1910.eqv σ _ (submodule_zmod_eq_lem_20 d)))
  have hβ : zmodZmodDef_58 p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (prime_zmod_iff_lem_2 _).1 β.isUnit
  have d' : zmodZmodDef_66 ((β : ZMod (p ^ (j + 1))) • matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0) ≠ 0 := by
    rw [matrix_linear_exists_of_zmod_lem_8]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_1358 d'
  have form : artinGaloisDef_1418 (matrix_linear_exists_lem g 0) = β.mulLeft ∘ artinGaloisDef_1418 (matrix_linear_exists_lem 1 0) := by rw [hg]; exact norm_eq_lem_112 _ _ _
  have theta : ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single 0 (ϱ : ℝ)) = ConvexMeasureNs86 W convexMeasureDef_470 (1 : MatrixLinearNs806 p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [matrix_linear_eq_lem_3306, matrix_linear_eq_lem_3306, form]
    exact congrArg _ (convex_measure_eq_lem_5488 (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (matrix_linear_exists_lem g 0) = O.G' (matrix_linear_exists_lem 1 0) := by
    rw [G', form]
    exact congrArg O.matrixLinearDef_1292 ((hG.zmod_lt_lem_36 h j.le_succ).2.2.2.1 β _ (submodule_zmod_eq_lem_20 d))
  beta_reduce
  rw [← form]
  refine O.zmod_eq_lem_280 h hG ((hq.integral_eq_lem_192 h hG g 0).congr h hG theta).convex_measure_mem_lem_12 (hq.integral_eq_lem_192 h hG 1 0).convex_measure_mem_lem_12 ?_
  rw [hq.convex_measure_eq_lem_4662 h hG (matrix_linear_ne_zero_lem_426 g 0), hq.convex_measure_eq_lem_4662 h hG d, unit, hg, matrix_linear_exists_of_zmod_lem_8, O.Z.convex_measure_ne_zero_of_zmod_lem_2 hq.convex_measure_ne_zero_lem_166 hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  convex_measure_ne_zero_lem_166 := hq.convex_measure_ne_zero_lem_166.smul c
  convex_measure_eq_lem_1910 := ⟨hq.convex_measure_eq_lem_1910.eqv.smul c, fun E hE => (hq.convex_measure_eq_lem_1910.coreArithmeticDef_824 E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  prop_fld_1324 L hL := by rw [convex_measure_eq_lem_1146, hq.prop_fld_1324 L hL, NNReal.coe_mul, mul_assoc]
  matrixLinearDef_1292 := by rw [O.convex_measure_mem_lem_444, hq.matrixLinearDef_1292, convex_measure_eq_lem_5054, mul_smul, O.Z.convex_measure_eq_lem_2454 hq.convex_measure_ne_zero_lem_166 c (by simp)]
  sum_ne_zero_of_abs_lem L hL := by rw [convex_measure_eq_lem_3852 hq.convex_measure_ne_zero_lem_166 hL, MatrixLinearExpansionNs, convex_measure_eq_lem_4244, hq.sum_ne_zero_of_abs_lem L hL, mul_zero]
private theorem Lift.convex_measure_prop_lem_824 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') {L} (hL : MatrixLinearNs1134 L) :
    MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (q L ⊞₂ q' L) (matrix_linear_le_lem_12 D η l j (ϱ + h_step_hyp_29182) (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.matrix_linear_eq_lem_10900
  obtain ⟨matrix_linear_eq_lem_3368, -, -, abs_le_lem_984, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hL hB
  rw [integral_lt_lem_6 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL]
  exact (convex_measure_le_lem_3902 matrix_linear_eq_lem_3368 (abs_le_lem_984 _ (convex_measure_eq_lem_7244 hq.convex_measure_ne_zero_lem_166)) (abs_le_lem_984 _ (convex_measure_eq_lem_7244 hq'.convex_measure_ne_zero_lem_166)) (hq.sum_ne_zero_of_abs_lem L hL)
    (hq'.sum_ne_zero_of_abs_lem L hL)).2 (by rw [hq.integral_eq_lem_164 h hG hq' hL, ← matrix_linear_le_lem_12, ← matrix_linear_le_lem_12, integral_eq_of_zmod_lem_4 h hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') : O.Lift (ϱ + h_step_hyp_29182) (γ + γ') fun E => q E ⊞₂ q' E := by
  have convex_measure_ne_zero_lem_166 := hq.convex_measure_ne_zero_lem_166.add hq'.convex_measure_ne_zero_lem_166
  have eqv := hq.convex_measure_eq_lem_1910.eqv.box hq'.convex_measure_eq_lem_1910.eqv
  have coreArithmeticDef_824 : ∀ L, MatrixLinearNs1134 L → ConvexMeasureConeNs14 (q L ⊞₂ q' L) := fun L hL => by
    simpa using (MatrixLinearExpansionNs.zmodZmodDef_58 hL (by have := h.val_fld_5902; omega) (convex_measure_eq_lem_7244 convex_measure_ne_zero_lem_166) (hq.convex_measure_prop_lem_824 h hG hq' hL)).1 0
  have d := matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) 0
  have matrixLinearDef_1292 : O.matrixLinearDef_1292 (q (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0)) ⊞₂ q' (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0))) =
      (ϱ + h_step_hyp_29182) • O.G' (matrix_linear_exists_lem 1 0) ⊞₂ O.Z.F (γ + γ') (zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0)) := by
    rw [O.convex_measure_eq_lem_3826 h hG (hq.integral_eq_lem_192 h hG 1 0).convex_measure_mem_lem_12 (hq'.integral_eq_lem_192 h hG 1 0).convex_measure_mem_lem_12, hq.convex_measure_eq_lem_4662 h hG d, hq'.convex_measure_eq_lem_4662 h hG d,
      (O.convex_measure_eq_lem_7658 h hG (O.abs_eq_lem_1128 h hG 1 hq.convex_measure_ne_zero_lem_166 d) (O.abs_eq_lem_1128 h hG 1 hq'.convex_measure_ne_zero_lem_166 d) _ _).2,
      O.Z.convex_measure_eq_lem_6122 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 d]
  refine ⟨convex_measure_ne_zero_lem_166, ⟨eqv, coreArithmeticDef_824⟩, fun E E' hE => ?_, fun L hL => ?_, zmod_eq_lem_800 (p := p) (j := j) 0 ▸ matrixLinearDef_1292,
    fun L hL => hq.convex_measure_prop_lem_824 h hG hq' hL⟩
  ·
    have split : ∀ L, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + h_step_hyp_29182) • IsMvpolyPolyIdealEqZeroPred12 W E' =
        (q L ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂ (q' L ⊞₂ h_step_hyp_29182 • IsMvpolyPolyIdealEqZeroPred12 W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, ConvexMeasureConeNs2 E' (c • IsMvpolyPolyIdealEqZeroPred12 W E') := fun c => (closed_abs_eq_lem_2 E').1.smul c _ (convex_measure_eq_lem_6708 hL.snd.1)
      rw [(convex_measure_eq_lem_7626 hL.mvpoly_poly_val_le_lem (hq.convex_measure_eq_lem_1910.coreArithmeticDef_824 L hL.computable_eq_lem_10) (hq'.convex_measure_eq_lem_1910.coreArithmeticDef_824 L hL.computable_eq_lem_10) (coreArithmeticDef_824 L hL.computable_eq_lem_10) (hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hL.computable_eq_lem_10)
        (hq'.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hL.computable_eq_lem_10) (fix ϱ) (fix h_step_hyp_29182)).2.2, convex_measure_mem_lem_142]
    exact (split _ (hE.matrix_linear_eq_lem_2346 id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.integral_eq_lem_192 h hG 1 0).box h hG (hq'.integral_eq_lem_192 h hG 1 0)).convex_measure_mem_lem_12
    have prod := (O.convex_measure_eq_lem_7658 h hG (O.abs_eq_lem_1128 h hG 1 convex_measure_ne_zero_lem_166 d) (O.abs_prop_lem_60 h hG 1).zero (ϱ + h_step_hyp_29182) 1).1
    rw [eqv.integral_eq_lem_164 (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910.eqv (submodule_zmod_eq_lem_20 d) hL, ← O.convex_measure_eq_lem_7314 h hG mem (convex_measure_eq_lem_5916 h hG 1 0).convex_measure_mem_lem_12, matrixLinearDef_1292]
    simpa using prod
theorem convex_measure_exists_of_tendsto_integral_lem {h_step_hyp_9052 : ℕ → ℝ → ℝ≥0} {qs : ℕ → ConvexMeasureNs1340 W (j + 1)} (hq : ∀ n, O.Lift ϱ (h_step_hyp_9052 n) (qs n))
    (hγ : ConvexMeasureNs1140 p γ) (e : Tendsto (fun n => ∫ μ, ((h_step_hyp_9052 n μ : ℝ) - γ μ) ^ 2 ∂zmodDef_38 p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have mvpoly_poly_deg_le_lem_6 : ∀ L, MatrixLinearNs1134 L → Tendsto (fun n => matrix_linear_le_lem_12 D η l j ϱ (h_step_hyp_9052 n) L) atTop (𝓝 (matrix_linear_le_lem_12 D η l j ϱ γ L)) :=
    fun L hL => tendsto_prop_lem_20 e fun n => integral_eq_lem_270 (hq n).convex_measure_ne_zero_lem_166 hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : ConvexMeasureNs1340 W (j + 1), ∀ L, MatrixLinearNs1134 L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (mvpoly_poly_deg_le_lem_6 L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).convex_measure_eq_lem_124 h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).convex_measure_eq_lem_1910.eqv g E hE] using lim _ (hE.convex_measure_eq_lem_1760 g)
  · exact closed_abs_eq_lem_10.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).convex_measure_eq_lem_1910.coreArithmeticDef_824 E hE)
  · refine tendsto_nhds_unique (tendsto_eq_lem_238 (lim _ (hE.matrix_linear_eq_lem_2346 id).computable_eq_lem_10) tendsto_const_nhds) ?_
    exact (tendsto_eq_lem_238 (lim E hE.computable_eq_lem_10) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (tendsto_eq_lem_540 (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).prop_fld_1324 L hL).symm
  · refine tendsto_nhds_unique (((convex_measure_eq_lem_5392 O.T.matrixLinearDef_1292).continuous.tendsto _).comp (lim _ (matrix_linear_eq_lem_8334 0))) ?_
    refine (tendsto_eq_lem_238 tendsto_const_nhds (tendsto_prop_lem_20 e fun n => ?_)).congr fun n => (hq n).matrixLinearDef_1292.symm
    rw [O.Z.lin_indep_integral_zmod_ne_zero_lem (hq n).convex_measure_ne_zero_lem_166 hγ (by simp), O.schemes_curves_eq_lem_2 h hG]
  · exact convex_measure_prop_of_tendsto_lem_12 (lim L hL) (mvpoly_poly_deg_le_lem_6 L hL) fun n => (hq n).sum_ne_zero_of_abs_lem L hL
theorem Lift.mass_2 (hq : O.Lift ϱ γ q) {L} (hL : MatrixLinearNs1134 L) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W L) (q L) = ϱ * (j * absDef_16 η) + ∫ μ, (γ μ : ℝ) ∂zmodDef_38 p := by
  have d := matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) 0
  have up := hG.zmod_lt_lem_36 h j.le_succ
  have is := matrix_linear_ne_zero_lem_40 (1 : MatrixLinearNs806 p j) 0
  have low : ∀ u ∈ IsAbsExistsPred384 G 1, ϱ * tensorLiouvilleDef_126 u (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0))) +
      tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.Z.F γ (zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0))) ≤ tensorLiouvilleDef_126 u (q (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0))) := fun u hu => by
    rw [← O.convex_measure_eq_lem_7314 h hG hu (hq.integral_eq_lem_192 h hG 1 0).convex_measure_mem_lem_12, ← O.convex_measure_eq_lem_7314 h hG hu (convex_measure_eq_lem_5916 h hG 1 0).convex_measure_mem_lem_12, hq.convex_measure_eq_lem_4662 h hG d,
      ← convex_measure_eq_lem_5064]
    exact convex_measure_le_lem_3684 _ _ _
  have top := low _ (convex_measure_eq_lem_5828 h hG 1 0).convex_measure_mem_lem_12
  have neg := low _ (supp_mem_lem_8 (W := W) (1 : MatrixLinearNs806 p j) 0 ▸ (matrix_linear_eq_lem_7606 h hG 1 _).convex_measure_mem_lem_12)
  have matrix_linear_eq_lem_3368 := (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) 0).matrix_linear_eq_lem_3368 (W := W)
  have abs_le_lem_984 := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 ((up.1.eqv.polynomial_rings_exists_lem (submodule_zmod_eq_lem_20 d)).on is.ge))
  have le := matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (q (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0)))
  obtain ⟨m₁, m₂⟩ := O.mass_2 h hG hq.convex_measure_ne_zero_lem_166 1 0 0
  have mG := up.2.2.2.2.1 _ (submodule_zmod_eq_lem_20 d)
  rw [ite_eq_left rfl, O.schemes_curves_eq_lem_2 h hG] at m₁ m₂
  rw [is.top] at m₁ abs_le_lem_984 le
  rw [convex_measure_eq_lem_500 (G.up _ _), convex_measure_eq_lem_500 (G.up _ _), mG] at abs_le_lem_984
  rw [convex_measure_eq_lem_500 (q _), convex_measure_eq_lem_500 (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right abs_le_lem_984] at neg
  rw [convex_measure_eq_zero_lem_496.integral_eq_lem_164 hq.convex_measure_eq_lem_1910.eqv (submodule_zmod_eq_lem_20 d) hL]
  linarith
end ConvexMeasureNs1798

end PlacedTensorLiouville.MatrixLinearNs370
