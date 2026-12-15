module
public import Proofs.CoreArithmetic.ConvexMeasureConeNs16GeneralPosition
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n j j' : ℕ}

structure ConvexMeasureConeNs (D : ConvexMeasureNs90 W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, ConvexMeasureNs1340 W j
  val_fld_5902 : 7 ≤ p
  convex_measure_ne_zero_lem_166 : ConvexMeasureNs1140 p γ
  lin_indep_exists_lem : ∀ k, ConvexMeasureNs1988 D (δ k) (X k)
  lim : Tendsto (fun k => primeIntegralPrimeDef_4 p γ (δ k)) atTop (𝓝 0)

variable {D : ConvexMeasureNs90 W} {γ γ' : ℝ → ℝ≥0}

def ConvexMeasureConeNs.Z (A : ConvexMeasureConeNs D γ) (j : ℕ) : ConvexMeasureNs1340 W j := fun E => limUnder atTop fun k => A.X k j E

theorem convex_measure_prop_of_tendsto_lem_12 {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, MatrixLinearExpansionNs Ξ (x k) (y k)) : MatrixLinearExpansionNs Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (convex_measure_le_lem_3508 _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := convex_measure_le_lem_1928 Ξ a (x k) b
    rw [(h k).core_arithmetic_eq_lem_7428] at h₁
    linarith [convex_measure_le_lem_3152 Ξ a (x k), convex_measure_le_lem_3152 Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {a b : Y} {x y : ℕ → Y}
omit [CoreArithmeticNs176 Y] in
theorem tendsto_eq_lem_540 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => tensorLiouvilleDef_126 (x k) (y k)) atTop (𝓝 (tensorLiouvilleDef_126 a b)) := by
  have := ((CoreArithmeticNs3666.cont_eq_lem_206 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem tendsto_eq_lem_238 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((CoreArithmeticNs3666.convex_measure_le_of_cont_lem_2 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem convex_measure_eq_lem_7686 (hp : 7 ≤ p) (h : CombinatoricsGraphNs812 p γ) : Nonempty (ConvexMeasureConeNs D γ) := by
  choose δ X F lt using fun k : ℕ => matrix_prop_lem_24 D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem convex_measure_eq_of_zmod_lem_116 (hp : 7 ≤ p) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * primeIntegralPrimeDef_4 p γ γ' := by
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, core_arithmetic_eq_lem_9036 hp hE h h hj, core_arithmetic_eq_lem_9036 hp hE h' h' hj, core_arithmetic_eq_lem_9036 hp hE h h' hj,
    convex_measure_eq_lem_7548 h h', min_self]
  ring

namespace ConvexMeasureConeNs
variable (A : ConvexMeasureConeNs D γ) {E : towerBound → ZMod (p ^ n)}

theorem tendsto_eq_lem_424 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← convex_measure_eq_of_zmod_lem_116 (D := D) A.val_fld_5902 hE A.convex_measure_ne_zero_lem_166 (A.lin_indep_exists_lem _).convex_measure_ne_zero_lem_166 hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem tendsto_eq_of_zmod_lem_10 {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.tendsto_eq_lem_424 (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.lin_indep_exists_lem a).convex_measure_eq_lem_124 A.val_fld_5902 (A.lin_indep_exists_lem b) le_rfl hE
  rw [core_arithmetic_le_lem_6284, core_arithmetic_le_lem_6284] at this
  exact this.trans_lt (hN a ha b hb)
theorem tendsto_eq_lem_216 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.tendsto_eq_of_zmod_lem_10 (ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE)

theorem zmod_eq_lem_698 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : MatrixLinearExpansionNs (matrixDerivDef_4 W n E) ((A.Z j).up n E) (low D n γ j E) :=
  convex_measure_prop_of_tendsto_lem_12 (A.tendsto_eq_lem_216 hj hE) (A.tendsto_eq_lem_424 hj hE) fun k => (A.lin_indep_exists_lem k).sum_ne_zero_of_abs_lem A.val_fld_5902 hj hE
theorem sum_ne_zero_of_abs_lem {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : MatrixLinearExpansionNs (matrixDerivDef_4 W j E) (A.Z j E) (convexMeasureDef_818 D j (fun _ => γ) E) := by
  have := A.zmod_eq_lem_698 le_rfl hE
  rwa [core_arithmetic_le_lem_6284, low, CoreArithmeticNs2898.convex_measure_eq_lem_604 (γ' := fun _ => γ) fun i hi => by simp [IsConvexMeasureLtPred4, hi]] at this

theorem matrixMatrixDef_4 (A' : ConvexMeasureConeNs D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * primeIntegralPrimeDef p γ γ' := by
  rw [← core_arithmetic_eq_lem_9036 (D := D) A.val_fld_5902 hE A.convex_measure_ne_zero_lem_166 A'.convex_measure_ne_zero_lem_166 hj]
  refine tendsto_nhds_unique (tendsto_eq_lem_540 (A.tendsto_eq_lem_216 hj hE) (A'.tendsto_eq_lem_216 hj' hE)) ?_
  simp only [fun k => (A.lin_indep_exists_lem k).integral_eq_lem_164 A.val_fld_5902 (A'.lin_indep_exists_lem k) hj hj' hE]
  exact tendsto_eq_lem_540 (A.tendsto_eq_lem_424 hj hE) (A'.tendsto_eq_lem_424 hj' hE)

theorem mass_2 {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (A.Z j E) = j * primeIntegralPrimeDef_2 p γ := by
  rw [← core_arithmetic_eq_lem_19550 (D := D) A.val_fld_5902 hE A.convex_measure_ne_zero_lem_166 le_rfl, ← core_arithmetic_le_lem_6284 (A.Z j)]
  refine tendsto_nhds_unique (tendsto_eq_lem_540 tendsto_const_nhds (A.tendsto_eq_lem_216 le_rfl hE)) ?_
  simp only [fun k => (A.lin_indep_exists_lem k).mass_2 A.val_fld_5902 le_rfl hE]
  exact tendsto_eq_lem_540 tendsto_const_nhds (A.tendsto_eq_lem_424 le_rfl hE)

theorem mvpoly_poly_eq_lem_20 {E : towerBound → ZMod (p ^ 0)} (hE : MatrixLinearNs1134 E) : A.Z 0 E = 0 := by
  have := A.matrixMatrixDef_4 A le_rfl le_rfl hE
  rw [core_arithmetic_le_lem_6284, convex_measure_eq_zero_lem_266, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem convex_measure_eq_lem_1910 (j : ℕ) : ConvexMeasureStruct116 (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.tendsto_eq_of_zmod_lem_10 hE).const_smul g) ?_
    simp only [fun k => (A.lin_indep_exists_lem k).eqv j g E hE]
    exact A.tendsto_eq_of_zmod_lem_10 (hE.convex_measure_eq_lem_1760 g)
  coreArithmeticDef_824 E hE := core_arithmetic_prop_lem_2202 A.val_fld_5902 hE (fun _ => A.convex_measure_ne_zero_lem_166) (A.sum_ne_zero_of_abs_lem hE)

omit [W.IsDense] in
theorem tensor_liouville_prop_lem_2 (β : (ZMod (p ^ j))ˣ) {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.lin_indep_exists_lem k).unit j β E hE]

theorem mvpolyPolyDef_12 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hE
  refine tendsto_nhds_unique (tendsto_eq_lem_238 (A.tendsto_eq_lem_216 hj (convex_measure_iff_lem_102.1 (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE _)).1)
    (A.tendsto_eq_lem_216 hj' h₂)) ?_
  simp only [fun k => (A.lin_indep_exists_lem k).sh n j j' i hj hj' hi E E' hE]
  exact tendsto_eq_lem_238 (A.tendsto_eq_lem_216 hj h₁) (A.tendsto_eq_lem_216 hj' h₂)

theorem convex_measure_eq_of_zmod_lem_602 {X : ∀ j, ConvexMeasureNs1340 W j} (F : ConvexMeasureNs1988 D γ X) {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : A.Z j E = X j E := by
  rw [← core_arithmetic_le_lem_6284 (A.Z j), ← core_arithmetic_le_lem_6284 (X j)]
  refine tendsto_nhds_unique (A.tendsto_eq_lem_216 le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.lin_indep_exists_lem k).convex_measure_eq_lem_124 A.val_fld_5902 F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.tendsto_eq_lem_424 le_rfl hE)

end ConvexMeasureConeNs

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
