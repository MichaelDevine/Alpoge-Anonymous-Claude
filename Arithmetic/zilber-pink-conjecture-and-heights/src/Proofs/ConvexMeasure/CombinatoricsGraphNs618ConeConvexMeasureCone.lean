module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618GeneralPosition
import Proofs.ConvexMeasure.MatrixLinearNs370SurjZmodLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618
@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
open _root_.PlacedTensorLiouville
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
theorem convex_measure_prop_of_tendsto_lem_12 {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, MatrixLinearExpansionNs Ξ (x k) (y k)) : MatrixLinearExpansionNs Ξ a b := by
  have lim : Tendsto (fun k => dist a (x k) + dist (y k) b) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))
  simp only [MatrixLinearExpansionNs] at h ⊢
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (convex_measure_le_lem_3508 _ _ _)
  linarith [h k, convex_measure_le_lem_1928 Ξ a (x k) b, convex_measure_le_lem_1928 Ξ (x k) (y k) b, convex_measure_le_lem_3152 Ξ a (x k),
    convex_measure_le_lem_3152 Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {a b : Y} {x y : ℕ → Y}
omit [CoreArithmeticNs176 Y] in
theorem tendsto_eq_lem_540 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => tensorLiouvilleDef_126 (x k) (y k)) atTop (𝓝 (tensorLiouvilleDef_126 a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem tendsto_eq_lem_238 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => convex_measure_eq_lem_7224 _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem convex_measure_eq_lem_7686 (hp : 7 ≤ p) (h : CombinatoricsGraphNs812 p γ) : Nonempty (ConvexMeasureConeNs D γ) := by
  choose δ X F lt using fun k : ℕ => matrix_prop_lem_24 D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem convex_measure_eq_of_zmod_lem_116 (hp : 7 ≤ p) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (h : ConvexMeasureNs1140 p γ)
    (h' : ConvexMeasureNs1140 p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * primeIntegralPrimeDef_4 p γ γ' := by
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, core_arithmetic_eq_lem_9036 hp hE h h hj, core_arithmetic_eq_lem_9036 hp hE h' h' hj,
    core_arithmetic_eq_lem_9036 hp hE h h' hj, convex_measure_eq_lem_7548 h h', min_self]
  ring
namespace ConvexMeasureConeNs
variable (A : ConvexMeasureConeNs D γ) {E : towerBound → ZMod (p ^ n)}
theorem tendsto_eq_lem_424 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * primeIntegralPrimeDef_4 p γ (A.δ k)) :=
    fun k => by
      rw [dist_comm, ← convex_measure_eq_of_zmod_lem_116 (D := D) A.val_fld_5902 hE A.convex_measure_ne_zero_lem_166 (A.lin_indep_exists_lem k).convex_measure_ne_zero_lem_166 hj, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem tendsto_eq_of_zmod_lem_10 {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) :
    Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d : ∀ k k', dist (A.X k j E) (A.X k' j E) =
      dist (low D j (A.δ k) j E) (low D j (A.δ k') j E) := fun k k' => by
    have e := (A.lin_indep_exists_lem k).convex_measure_eq_lem_124 A.val_fld_5902 (A.lin_indep_exists_lem k') le_rfl hE
    rwa [core_arithmetic_le_lem_6284, core_arithmetic_le_lem_6284] at e
  have c := (A.tendsto_eq_lem_424 le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simpa only [d] using c
theorem tendsto_eq_lem_216 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.tendsto_eq_of_zmod_lem_10 (hE.comp (inj_zmod_eq_lem_18 hj))
theorem zmod_eq_lem_698 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : MatrixLinearExpansionNs (matrixDerivDef_4 W n E) ((A.Z j).up n E) (low D n γ j E) :=
  convex_measure_prop_of_tendsto_lem_12 (A.tendsto_eq_lem_216 hj hE) (A.tendsto_eq_lem_424 hj hE) fun k => (A.lin_indep_exists_lem k).sum_ne_zero_of_abs_lem A.val_fld_5902 hj hE
theorem sum_ne_zero_of_abs_lem {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) :
    MatrixLinearExpansionNs (matrixDerivDef_4 W j E) (A.Z j E) (convexMeasureDef_818 D j (fun _ => γ) E) := by
  have h := A.zmod_eq_lem_698 le_rfl hE
  rwa [core_arithmetic_le_lem_6284, low,
    CoreArithmeticNs2898.convex_measure_eq_lem_604 (γ' := fun _ => γ) (fun i hi => by simp [IsConvexMeasureLtPred4, hi]) E] at h
theorem matrixMatrixDef_4 (A' : ConvexMeasureConeNs D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * primeIntegralPrimeDef p γ γ' := by
  rw [← core_arithmetic_eq_lem_9036 (D := D) A.val_fld_5902 hE A.convex_measure_ne_zero_lem_166 A'.convex_measure_ne_zero_lem_166 hj]
  exact tendsto_nhds_unique (tendsto_eq_lem_540 (A.tendsto_eq_lem_216 hj hE) (A'.tendsto_eq_lem_216 hj' hE)) <|
    (tendsto_eq_lem_540 (A.tendsto_eq_lem_424 hj hE) (A'.tendsto_eq_lem_424 hj' hE)).congr fun k =>
    ((A.lin_indep_exists_lem k).integral_eq_lem_164 A.val_fld_5902 (A'.lin_indep_exists_lem k) hj hj' hE).symm
theorem mass_2 {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (A.Z j E) = j * primeIntegralPrimeDef_2 p γ := by
  rw [← core_arithmetic_eq_lem_19550 (D := D) A.val_fld_5902 hE A.convex_measure_ne_zero_lem_166 le_rfl]
  refine tendsto_nhds_unique (tendsto_eq_lem_540 tendsto_const_nhds (A.tendsto_eq_of_zmod_lem_10 hE)) ?_
  refine (tendsto_eq_lem_540 tendsto_const_nhds (A.tendsto_eq_lem_424 le_rfl hE)).congr fun k => ?_
  have e := (A.lin_indep_exists_lem k).mass_2 A.val_fld_5902 le_rfl hE
  rw [core_arithmetic_le_lem_6284] at e
  exact e.symm
theorem mvpoly_poly_eq_lem_20 {E : towerBound → ZMod (p ^ 0)} (hE : MatrixLinearNs1134 E) : A.Z 0 E = 0 := by
  have h := A.matrixMatrixDef_4 A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [core_arithmetic_le_lem_6284, convex_measure_eq_zero_lem_266] at h
  simpa [norm_integral_eq_of_measurable_lem] using h
theorem convex_measure_eq_lem_1910 (j : ℕ) : ConvexMeasureStruct116 (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.tendsto_eq_of_zmod_lem_10 hE))
    ((A.tendsto_eq_of_zmod_lem_10 (hE.convex_measure_eq_lem_1760 g)).congr fun k => ((A.lin_indep_exists_lem k).eqv j g E hE).symm)
  coreArithmeticDef_824 _ hE := core_arithmetic_prop_lem_2202 A.val_fld_5902 hE (fun _ => A.convex_measure_ne_zero_lem_166) (A.sum_ne_zero_of_abs_lem hE)
omit [W.IsDense] in
theorem tensor_liouville_prop_lem_2 (β : (ZMod (p ^ j))ˣ) {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) :
    A.Z j (fun ω => β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k => (A.lin_indep_exists_lem k).unit j β E hE)
theorem mvpolyPolyDef_12 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hE
  have h₃ := (convex_measure_iff_lem_102.1 (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1
  exact tendsto_nhds_unique (tendsto_eq_lem_238 (A.tendsto_eq_lem_216 hj h₃) (A.tendsto_eq_lem_216 hj' h₂))
    ((tendsto_eq_lem_238 (A.tendsto_eq_lem_216 hj h₁) (A.tendsto_eq_lem_216 hj' h₂)).congr fun k =>
      ((A.lin_indep_exists_lem k).sh n j j' i hj hj' hi E E' hE).symm)
theorem convex_measure_eq_of_zmod_lem_602 {X : ∀ j, ConvexMeasureNs1340 W j} (F : ConvexMeasureNs1988 D γ X) {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.tendsto_eq_of_zmod_lem_10 hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.tendsto_eq_lem_424 le_rfl hE)).congr fun k => ?_
  have e := (A.lin_indep_exists_lem k).convex_measure_eq_lem_124 A.val_fld_5902 F le_rfl hE
  rw [core_arithmetic_le_lem_6284, core_arithmetic_le_lem_6284] at e
  exact e.symm
end ConvexMeasureConeNs
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
