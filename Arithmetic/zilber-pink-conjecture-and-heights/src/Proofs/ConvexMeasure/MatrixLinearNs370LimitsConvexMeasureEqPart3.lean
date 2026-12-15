module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Lift
public import Proofs.ConvexMeasure.ConvexMeasureNs198IntegrableSuppEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_le_lem_3152 convex_measure_le_lem_3508 convex_measure_le_lem_1928)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace MatrixLinearNs1332
variable [W.IsDense] {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
  {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L)
include hγ hL
theorem convex_measure_eq_lem_3852 (c : ℝ≥0) : matrix_linear_le_lem_12 D η l j (c * ϱ) (c • γ) L = c • matrix_linear_le_lem_12 D η l j ϱ γ L := by
  have e : IsConvexMeasureEqZeroPred18 η l j (c * ϱ) (c • γ) = c • IsConvexMeasureEqZeroPred18 η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, IsConvexMeasureEqZeroPred18]; split_ifs <;> simp [mul_add] <;> ring
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, e]; exact (sum_integral_mem_of_zmod_lem_6 (convex_measure_eq_lem_7244 hγ) (fun _ => ConvexMeasureNs1140.const 0) c hL).2.1
include hγ'
theorem integral_lt_lem_6 : matrix_linear_le_lem_12 D η l j (ϱ + h_step_hyp_29182) (γ + γ') L = matrix_linear_le_lem_12 D η l j ϱ γ L ⊞₂ matrix_linear_le_lem_12 D η l j h_step_hyp_29182 γ' L := by
  have e : IsConvexMeasureEqZeroPred18 η l j (ϱ + h_step_hyp_29182) (γ + γ') = IsConvexMeasureEqZeroPred18 η l j ϱ γ + IsConvexMeasureEqZeroPred18 η l j h_step_hyp_29182 γ' := by
    funext i μ; simp only [Pi.add_apply, IsConvexMeasureEqZeroPred18]; split_ifs <;> simp [add_mul] <;> ring
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, matrix_linear_le_lem_12, e]; exact (sum_integral_mem_of_zmod_lem_6 (convex_measure_eq_lem_7244 hγ) (convex_measure_eq_lem_7244 hγ') 0 hL).1
theorem integral_eq_lem_270 (h : ConvexMeasureNs1122 p η l) :
    dist (matrix_linear_le_lem_12 D η l j ϱ γ L) (matrix_linear_le_lem_12 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂zmodDef_38 p := by
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, integral_eq_of_zmod_lem_4 h hγ hγ hL, integral_eq_of_zmod_lem_4 h hγ' hγ' hL, integral_eq_of_zmod_lem_4 h hγ hγ' hL,
    ← (D.matrix_linear_eq_lem_6890 convexMeasureDef_470).trans (D.convex_measure_eq_lem_2316 (by have := h.val_fld_5902; omega)), ConvexMeasureNs1140.integral_eq_lem_212
        (D.B convexMeasureDef_470).convex_measure_eq_zero_lem_168 hγ hγ']
  ring
end MatrixLinearNs1332

private theorem integral_eq_zero_lem_28 {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 := by
  exact integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])
section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_prop_lem_20 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist
    (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]; simpa [← hx] using hr.sqrt
variable [CoreArithmeticNs3666 X]
private theorem tendsto_eq_lem_540 (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => tensorLiouvilleDef_126 (x n) b) atTop (𝓝 (tensorLiouvilleDef_126 a b)) := by
  exact (((CoreArithmeticNs3666.cont_eq_lem_206 (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem tendsto_eq_lem_238 [CoreArithmeticNs176 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem convex_measure_prop_of_tendsto_lem_12 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, MatrixLinearExpansionNs Ξ (x n)
        (y n)) : MatrixLinearExpansionNs Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b))))
    fun n => ?_) (convex_measure_le_lem_3508 _ _ _)
  linarith [convex_measure_le_lem_1928 Ξ a (x n) b, convex_measure_le_lem_1928 Ξ (x n) (y n) b, convex_measure_le_lem_3152 Ξ a (x n), convex_measure_le_lem_3152 Ξ
      (y n) b,
    show convexMeasureDef_746 Ξ (x n) (y n) = 0 from h n]
end Limits

section Helpers
variable [W.IsDense] {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L)
private theorem matrix_linear_ne_zero_lem_310 : (Finsupp.single 0 1 : ArtinGaloisStruct14 p) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
include hL
private theorem convex_measure_prop_lem_1008 (h : ConvexMeasureNs1122 p η l) {ϱ γ} (hγ : ConvexMeasureNs1140 p γ) {x : W.M.F}
    (hx : MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) x (matrix_linear_le_lem_12 D η l j ϱ γ L)) : ConvexMeasureConeNs14 x := by
  have := (MatrixLinearExpansionNs.zmodZmodDef_58 hL (by have := h.val_fld_5902; omega) (convex_measure_eq_lem_7244 hγ) hx).1 0
  rwa [CoreArithmeticNs3666.zero_smul', convex_measure_eq_lem_2852] at this
end Helpers

namespace ConvexMeasureNs1798
open _root_.PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs580 hiding convex_measure_eq_lem_3852
open MatrixLinearNs1332
variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem convex_measure_prop_lem_1486 : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨ConvexMeasureNs1140.const 0, (hG.zmod_lt_lem_36 h j.le_succ).1, by simpa using (hG.zmod_lt_lem_36 h j.le_succ).2.2.1,
    fun L hL => by simp [convex_measure_eq_of_zmod_lem_604 h hG hL], by rw [O.Z.integral_ne_zero_lem_4 matrix_linear_ne_zero_lem_310, convex_measure_eq_lem_2852, one_smul],
    fun L hL => (hG.convex_measure_prop_lem_672 h hL).2⟩
theorem convex_measure_prop_lem_18 : O.Lift 1 1 (convexMeasureDef_394 G) := by
  exact ⟨ConvexMeasureNs1140.const 1, hG.convex_measure_eq_lem_4822 h, by simpa using hG.zmod_eq_lem_384 h,
      fun L hL => by simp [(hG.convex_measure_prop_lem_636 h hL).1],
    by rw [O.submodule_zmod_eventually_lem_2 h hG (matrix_linear_ne_zero_lem_162 0), zmod_eq_lem_800, one_smul], fun L hL => (hG.convex_measure_prop_lem_672 h hL).1⟩
variable {O} {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ConvexMeasureNs1340 W (j + 1)}
theorem Lift.convex_measure_eq_lem_4662 (hq : O.Lift ϱ γ q) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    O.matrixLinearDef_1292 (q (artinGaloisDef_1418 a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (zmodZmodDef_66 a) := by
  obtain ⟨g, rfl⟩ := matrix_linear_eq_lem_1358 ha
  have e := fun {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) => ((O.T.tendsto_eq_lem_162 g _).trans (congrArg O.T.matrixLinearDef_1292.convexMeasureDef_370
    ((convex_measure_eq_lem_3716 g _).trans (hx.matrix_linear_eq_lem_5400 g (matrix_linear_ne_zero_lem_162 0))))).symm
  exact (e hq.convex_measure_eq_lem_1910.eqv).trans ((congrArg _ hq.matrixLinearDef_1292).trans ((convex_measure_eq_lem_1150 _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((convex_measure_eq_zero_lem_1064 _ _ _ _).trans
    (congrArg _ (e (hG.zmod_lt_lem_36 h j.le_succ).1.eqv).symm))
    (by rw [← zmod_eq_lem_800 (j := j) 0]; exact O.core_arithmetic_eq_lem_21950 h hG hq.convex_measure_ne_zero_lem_166 g (matrix_linear_ne_zero_lem_162 0)))))
theorem Lift.integral_eq_lem_192 (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs606 G g (Finsupp.single i ϱ) (q (artinGaloisDef_1418
    (matrix_linear_exists_lem g i))) := by
  exact matrix_linear_prop_lem_2054 h hG g i hq.convex_measure_eq_lem_1910.eqv hq.le hq.prop_fld_1324
private theorem Lift.convex_measure_mem_lem_12 (hq : O.Lift ϱ γ q) : q (artinGaloisDef_1418 (convexMeasureDef_40 0)) ∈ IsAbsExistsPred384 G 1 := by
  simpa only [matrix_linear_ne_zero_lem_858] using (hq.integral_eq_lem_192 h hG 1 0).convex_measure_mem_lem_12
theorem Lift.integral_eq_lem_164 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') {L} (hL : MatrixLinearNs1134 L) :
    tensorLiouvilleDef_126 (q L) (q' L) = ϱ * h_step_hyp_29182 * (j * absDef_16 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂zmodDef_38 p := by
  have pl := O.convex_measure_eq_lem_7658 h hG (O.abs_eq_lem_1128 h hG 1 hq.convex_measure_ne_zero_lem_166 matrix_linear_ne_zero_lem_310) (O.abs_eq_lem_1128 h hG 1 hq'.convex_measure_ne_zero_lem_166 matrix_linear_ne_zero_lem_310) ϱ h_step_hyp_29182
  simp only [matrix_linear_ne_zero_lem_858] at pl
  rw [Eqv.integral_eq_lem_164 hq.convex_measure_eq_lem_1910.eqv hq'.convex_measure_eq_lem_1910.eqv (matrix_linear_eq_lem_8334 0) hL, ← O.convex_measure_eq_lem_7314 h hG (hq.convex_measure_mem_lem_12 h hG) (hq'.convex_measure_mem_lem_12 h hG),
    hq.matrixLinearDef_1292, hq'.matrixLinearDef_1292, pl.1, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 matrix_linear_ne_zero_lem_310, O.schemes_curves_eq_lem_2 h hG]
theorem Lift.convex_measure_eq_lem_124 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : MatrixLinearNs1134 L) :
    dist (q L) (q' L) = dist (matrix_linear_le_lem_12 D η l j ϱ γ L) (matrix_linear_le_lem_12 D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, hq.integral_eq_lem_164 h hG hq hL, hq'.integral_eq_lem_164 h hG hq' hL,
      hq.integral_eq_lem_164 h hG hq' hL,
    integral_eq_of_zmod_lem_4 h hq.convex_measure_ne_zero_lem_166 hq.convex_measure_ne_zero_lem_166 hL, integral_eq_of_zmod_lem_4 h hq'.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL, integral_eq_of_zmod_lem_4 h hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL]
theorem Lift.convex_measure_mem_lem_14 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[zmodDef_38 p] γ') {L}
    (hL : MatrixLinearNs1134 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.convex_measure_eq_lem_124 h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    integral_eq_lem_270 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL h, integral_eq_zero_lem_28 e]
theorem Lift.tensor_liouville_prop_lem_2 (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : MatrixLinearNs1134 L) :
    q (fun ω => β * L ω) = q L := by
  have hd : zmodZmodDef_58 p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [bij_zmod_eq_lem_6]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : IsSubmoduleIffPred42 p j := (β : ZMod (p ^ (j + 1))) • convexMeasureDef_40 0 with matrix_linear_eq_lem_13958
  have ha : zmodZmodDef_66 a ≠ 0 := by rw [matrix_linear_eq_lem_13958, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800]; exact smul_ne_zero hd matrix_linear_ne_zero_lem_310
  have fa : artinGaloisDef_1418 a = fun ω => β * artinGaloisDef_1418 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j) ω := by rw [matrix_linear_eq_lem_13958]; exact norm_eq_lem_112 (ι := convexMeasureDef_470) _ _
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_1358 ha
  have matrix_eq_lem_2602 : q (artinGaloisDef_1418 a) ∈ IsAbsExistsPred384 G 1 := hg ▸ (MatrixLinearNs606.congr h hG (hq.integral_eq_lem_192 h hG g 0) (by
    rw [matrix_linear_eq_lem_3306, matrix_linear_eq_lem_3306, hg, matrix_linear_ne_zero_lem_858, fa, convex_measure_eq_lem_5488 (fun _ _ e => congrArg (β.1 * ·) e)
      fun _ _ e => (Units.mul_right_inj β).1 e] : _ = ConvexMeasureNs86 W convexMeasureDef_470 1 (Finsupp.single 0 ϱ))).convex_measure_mem_lem_12
  obtain ⟨σ, rfl⟩ := MatrixLinearNs1134.conj (matrix_linear_eq_lem_8334 (j := j) 0) hL
  rw [← hq.convex_measure_eq_lem_1910.eqv σ _ (matrix_linear_eq_lem_8334 0), show (fun ω => β.1 * convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) ω) = convex_measure_eq_lem_1760 σ
      (artinGaloisDef_1418 a) by
    rw [fa]; rfl, ← hq.convex_measure_eq_lem_1910.eqv σ _ (submodule_zmod_eq_lem_20 ha), O.zmod_eq_lem_280 h hG matrix_eq_lem_2602 (hq.convex_measure_mem_lem_12 h hG) (by
    rw [hq.convex_measure_eq_lem_4662 h hG ha, hq.matrixLinearDef_1292, ConvexMeasureNs1798.G', ConvexMeasureNs1798.G', fa,
      (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.1 β _ (matrix_linear_eq_lem_8334 0), matrix_linear_eq_lem_13958, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800,
          O.Z.convex_measure_ne_zero_of_zmod_lem_2 hq.convex_measure_ne_zero_lem_166 hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E := by
  exact ⟨hq.convex_measure_ne_zero_lem_166.smul c, ⟨hq.convex_measure_eq_lem_1910.eqv.smul c, fun E hE u hu =>
      (convex_measure_eq_lem_1146 c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.convex_measure_eq_lem_1910.coreArithmeticDef_824 E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL => by rw [convex_measure_eq_lem_1146, hq.prop_fld_1324 L hL]; push_cast; ring,
    by beta_reduce; rw [O.convex_measure_mem_lem_444 c, hq.matrixLinearDef_1292, convex_measure_eq_lem_5054, smul_smul, O.Z.convex_measure_eq_lem_2454 hq.convex_measure_ne_zero_lem_166 c matrix_linear_ne_zero_lem_310],
    fun L hL => by
      rw [convex_measure_eq_lem_3852 hq.convex_measure_ne_zero_lem_166 hL c]
      exact (convex_measure_eq_lem_4244 _ _ _ c).trans (by rw [(hq.sum_ne_zero_of_abs_lem L hL : convexMeasureDef_746 _ _ _ = 0), mul_zero])⟩
private theorem Lift.convex_measure_prop_lem_824 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') {L} (hL : MatrixLinearNs1134 L) :
    MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (q L ⊞₂ q' L) (matrix_linear_le_lem_12 D η l j (ϱ + h_step_hyp_29182) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.matrix_linear_eq_lem_10900
  have k := convex_measure_prop_of_zmod_lem_252 (D := D) hL hB
  rw [integral_lt_lem_6 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL]
  exact (convex_measure_le_lem_3902 k.1 (k.2.2.2.1 _ (convex_measure_eq_lem_7244 hq.convex_measure_ne_zero_lem_166)) (k.2.2.2.1 _
      (convex_measure_eq_lem_7244 hq'.convex_measure_ne_zero_lem_166))
    (hq.sum_ne_zero_of_abs_lem L hL) (hq'.sum_ne_zero_of_abs_lem L hL)).2 ((integral_eq_of_zmod_lem_4 h hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hL).trans
        (hq.integral_eq_lem_164 h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') : O.Lift (ϱ + h_step_hyp_29182)
    (γ + γ') fun E => q E ⊞₂ q' E := by
  have hN : ∀ L, MatrixLinearNs1134 L → ConvexMeasureConeNs14 (q L ⊞₂ q' L) := fun L hL =>
    convex_measure_prop_lem_1008 hL h (hq.convex_measure_ne_zero_lem_166.add hq'.convex_measure_ne_zero_lem_166) (hq.convex_measure_prop_lem_824 h hG hq' hL)
  have pl := O.convex_measure_eq_lem_7658 h hG (O.abs_eq_lem_1128 h hG 1 hq.convex_measure_ne_zero_lem_166 matrix_linear_ne_zero_lem_310) (O.abs_eq_lem_1128 h hG 1 hq'.convex_measure_ne_zero_lem_166 matrix_linear_ne_zero_lem_310) ϱ h_step_hyp_29182
  simp only [matrix_linear_ne_zero_lem_858] at pl
  refine ⟨hq.convex_measure_ne_zero_lem_166.add hq'.convex_measure_ne_zero_lem_166, ⟨hq.convex_measure_eq_lem_1910.eqv.box hq'.convex_measure_eq_lem_1910.eqv, hN⟩, fun E E' hE => ?_, fun L hL => ?_,
    ?_, fun L hL => hq.convex_measure_prop_lem_824 h hG hq' hL⟩
  · have hS : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') := hE.matrix_linear_eq_lem_2346 id
    have pr := fun {Z} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z E')) => convex_measure_eq_lem_7626 IsConvexMeasureExistsPred82.mvpoly_poly_val_le_lem (hq.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ IsConvexMeasureExistsPred82.computable_eq_lem_10)
      (hq'.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ IsConvexMeasureExistsPred82.computable_eq_lem_10) (hN _ IsConvexMeasureExistsPred82.computable_eq_lem_10) (hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem IsConvexMeasureExistsPred82.computable_eq_lem_10) (hq'.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem IsConvexMeasureExistsPred82.computable_eq_lem_10)
      ((convex_measure_eq_zero_lem_496.smul ϱ).polynomial_rings_exists_lem hE.snd) ((convex_measure_eq_zero_lem_496.smul h_step_hyp_29182).polynomial_rings_exists_lem hE.snd)
    beta_reduce
    rw [← convex_measure_mem_lem_142, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.matrix_linear_eq_lem_10900
    have k := convex_measure_prop_of_zmod_lem_252 (D := D) hL hB
    have u := (convex_measure_le_lem_3902 k.1 (k.2.2.2.1 _ (convex_measure_eq_lem_7244 (hq.convex_measure_ne_zero_lem_166.add hq'.convex_measure_ne_zero_lem_166)))
      (k.2.2.2.1 _ (convex_measure_eq_lem_7244 (ϱ := 1) (ConvexMeasureNs1140.const 0)))
      (hq.convex_measure_prop_lem_824 h hG hq' hL) (hG.convex_measure_prop_lem_672 h hL).2).1.trans_eq
      (integral_eq_of_zmod_lem_4 (γ' := 0) h (hq.convex_measure_ne_zero_lem_166.add hq'.convex_measure_ne_zero_lem_166) (ConvexMeasureNs1140.const 0) hL)
    have lo := convex_measure_le_lem_3684 (G.up (j + 1) L) (q L) (q' L)
    rw [convex_measure_eq_lem_500 (G.up _ L) (q L), convex_measure_eq_lem_500 (G.up _ L) (q' L), convex_measure_eq_lem_500 (G.up _ L), hq.prop_fld_1324 L hL,
      hq'.prop_fld_1324 L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.convex_measure_eq_lem_3826 h hG (hq.convex_measure_mem_lem_12 h hG) (hq'.convex_measure_mem_lem_12 h hG), hq.matrixLinearDef_1292, hq'.matrixLinearDef_1292, pl.2,
        O.Z.convex_measure_eq_lem_6122 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 matrix_linear_ne_zero_lem_310]
theorem convex_measure_exists_of_tendsto_integral_lem {h_step_hyp_9052 : ℕ → ℝ → ℝ≥0} {qs : ℕ → ConvexMeasureNs1340 W (j + 1)} (hq : ∀ n, O.Lift ϱ (h_step_hyp_9052 n)
    (qs n))
    (hγ : ConvexMeasureNs1140 p γ) (e : Tendsto (fun n => ∫ μ, ((h_step_hyp_9052 n μ : ℝ) - γ μ) ^ 2 ∂zmodDef_38 p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : MatrixLinearNs1134 L) => tendsto_prop_lem_20 e fun n => integral_eq_lem_270 (D := D) (ϱ := ϱ)
      (j := j) (hq n).convex_measure_ne_zero_lem_166 hγ hL h
  have ql := fun {L} (hL : MatrixLinearNs1134 L) => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn => ((hq m).convex_measure_eq_lem_124 h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have norm_sum_eq_lem_28 := fun {L} (hL : MatrixLinearNs1134 L) => convex_measure_prop_of_tendsto_lem_12 (ql hL) (dl hL) fun n => (hq n).sum_ne_zero_of_abs_lem _ hL
  refine ⟨fun L => limUnder atTop (qs · L), hγ, ⟨fun g E hE => ?_, fun E hE => convex_measure_prop_lem_1008 hE h hγ
      (norm_sum_eq_lem_28 hE)⟩,
    fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => norm_sum_eq_lem_28 hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n => (hq n).convex_measure_eq_lem_1910.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (tendsto_eq_lem_238 (ql (hE.matrix_linear_eq_lem_2346 id).computable_eq_lem_10) tendsto_const_nhds)
      ((tendsto_eq_lem_238 (ql hE.computable_eq_lem_10) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (tendsto_eq_lem_540 (ql hL) _)
      (tendsto_const_nhds.congr fun n => ((hq n).prop_fld_1324 L hL).symm)
  · exact tendsto_nhds_unique (O.T.matrixLinearDef_1292.convex_measure_le_lem_844.continuous.tendsto _ |>.comp (ql (matrix_linear_eq_lem_8334 0)))
      ((tendsto_eq_lem_238 tendsto_const_nhds (tendsto_prop_lem_20 e fun n => by
        rw [O.Z.lin_indep_integral_zmod_ne_zero_lem (hq n).convex_measure_ne_zero_lem_166 hγ matrix_linear_ne_zero_lem_310, O.schemes_curves_eq_lem_2 h hG])).congr fun n => (hq n).matrixLinearDef_1292.symm)
theorem Lift.mass_2 (hq : O.Lift ϱ γ q) {L} (hL : MatrixLinearNs1134 L) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W L) (q L) = ϱ * (j * absDef_16 η) + ∫ μ, (γ μ : ℝ) ∂zmodDef_38 p := by
  have top := (matrix_linear_ne_zero_lem_40 (p := p) (j := j) 1 0).top (W := W)
  have matrix_linear_ne_zero_lem_350 := (convex_measure_eq_lem_5828 h hG 1 0).convex_measure_mem_lem_12
  have core_arithmetic_mem_lem_184 := (matrix_linear_eq_lem_7606 h hG 1 (Finsupp.single 0 (-1))).convex_measure_mem_lem_12
  have mG := (convex_measure_eq_lem_5916 h hG 1 0).convex_measure_mem_lem_12
  have mvpolyPolyDef_182 := O.convex_measure_eq_lem_1214 h hG hq.convex_measure_ne_zero_lem_166 0 0
  rw [supp_mem_lem_8] at core_arithmetic_mem_lem_184
  simp only [matrix_linear_ne_zero_lem_858] at top matrix_linear_ne_zero_lem_350 mG
  rw [← top] at matrix_linear_ne_zero_lem_350
  have o := O.convex_measure_eq_lem_3826 h hG core_arithmetic_mem_lem_184 matrix_linear_ne_zero_lem_350
  rw [matrix_linear_eq_zero_lem_628] at o
  rw [Eqv.integral_eq_lem_164 convex_measure_eq_zero_lem_496 hq.convex_measure_eq_lem_1910.eqv (matrix_linear_eq_lem_8334 0) hL, ← top, ← O.convex_measure_eq_lem_7314 h hG matrix_linear_ne_zero_lem_350 (hq.convex_measure_mem_lem_12 h hG), hq.matrixLinearDef_1292,
    CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_5946 ((convex_measure_eq_lem_5090 _ _).trans (o.symm.trans O.T.matrixLinearDef_1292.convex_measure_eq_zero_lem_500))
        (CoreArithmeticNs3666.ConvexMeasureNs1122.smul ?_ ϱ) ?_, convex_measure_eq_lem_5064,
    O.convex_measure_eq_lem_7314 h hG matrix_linear_ne_zero_lem_350 mG, mvpolyPolyDef_182.1, if_pos rfl, top, (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 _ (matrix_linear_eq_lem_8334 0),
        O.schemes_curves_eq_lem_2 h hG]
  · rw [CoreArithmeticNs3666.ConvexMeasureNs1122, O.convex_measure_eq_lem_7314 h hG mG matrix_linear_ne_zero_lem_350, O.convex_measure_eq_lem_7314 h hG mG core_arithmetic_mem_lem_184, add_comm]
    exact convex_measure_eq_zero_lem_354 (((hG.zmod_lt_lem_36 h j.le_succ).1.eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 0)).on (le_of_eq
        (matrix_linear_ne_zero_lem_40 1 0).symm))
  · rw [CoreArithmeticNs3666.ConvexMeasureNs1122, convex_measure_eq_lem_500, convex_measure_eq_lem_500 _ (O.matrixLinearDef_1292 _), mvpolyPolyDef_182.1, mvpolyPolyDef_182.2, add_neg_cancel]
end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
