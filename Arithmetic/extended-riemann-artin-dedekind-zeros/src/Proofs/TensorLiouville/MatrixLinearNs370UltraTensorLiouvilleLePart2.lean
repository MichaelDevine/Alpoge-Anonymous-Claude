module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefectPart2
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureHomNsHomConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureOneNsOneIntegrableNormIntegralPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open ConvexMeasureNs34
def TensorLiouvilleUltraNs2.tensor_liouville_le_lem_2 {G G' : Type} [Group G] [Group G'] {S T : MatrixLinearNs1402 K G} (E : TensorLiouvilleUltraNs2 𝒰 S T) (ρ : G' →* G) :
    TensorLiouvilleUltraNs2 𝒰 (S.tensor_liouville_le_lem_2 ρ) (T.tensor_liouville_le_lem_2 ρ) :=
  { toExt := E.toExt.tensor_liouville_le_lem_2 ρ, U := E.U, U' := E.U', prop_fld_886 := E.prop_fld_886, prop_fld_2046 := E.prop_fld_2046, matrixLinearDef_1292 := E.matrixLinearDef_1292
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem CoreArithmeticNs236.convex_measure_le_lem_8 {N : I → ConvexMeasureNs826.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) :
    CoreArithmeticNs236 𝒰 fun i => (x i).convex_measure_le_lem_8 A :=
  ConvexMeasureOneNs.TensorLiouvilleNs82.convex_measure_le_lem_4340 (.of_forall fun i => FilteredRingGrading.convex_measure_prop_lem_1338 (x i) A)
theorem TensorLiouvilleNs96.tendsto_eq_lem_524 {N : I → ConvexMeasureNs826.{0} K} {Ω} (U : TensorLiouvilleNs96 𝒰 N Ω) (h : ∀ i, (N i).mass_2 = 1) {x}
    (hx : CoreArithmeticNs236 𝒰 x) : Tendsto (fun i => norm_integral_eq_of_measurable_lem (x i)) 𝒰 (𝓝 (norm_integral_eq_of_measurable_lem (U.lim x))) := by
  have hsq := (U.tendsto_eq_lem_540 h hx hx).sqrt
  simpa only [convex_measure_eq_zero_lem_266, Real.sqrt_sq (dist_nonneg : (0 : ℝ) ≤ dist _ _), norm_integral_eq_of_measurable_lem] using hsq
namespace TensorLiouvilleUltraNs2
variable {G : Type} [Group G] {S T : MatrixLinearNs1402 K G} (E : TensorLiouvilleUltraNs2 𝒰 S T) {x : I → S.src.M.F}
  (hx : CoreArithmeticNs236 𝒰 x)
include hx
theorem tendsto_eq_lem_48 (y : S.src.M.F) :
    Tendsto (fun n => tensorLiouvilleDef_126 (x n) y) 𝒰 (𝓝 (tensorLiouvilleDef_126 (E.U.lim x) (E.i.convexMeasureDef_370 y))) := by
  rw [E.tensor_liouville_eq_lem_556]
  exact E.U.tendsto_eq_lem_540 (fun _ => S.src.one) hx (CoreArithmeticNs236.const y)
theorem tensor_liouville_eq_lem_256 (y : S.src.M.F) :
    CoreArithmeticNs236 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.convexMeasureDef_370 y := by
  rw [E.tensor_liouville_eq_lem_556]
  exact ⟨CoreArithmeticNs236.box (fun _ => S.src.one) hx (CoreArithmeticNs236.const y),
    E.U.tensor_liouville_eq_lem_670 (fun _ => S.src.one) hx (CoreArithmeticNs236.const y)⟩
theorem tendsto_eq_lem_444 (y y' : S.src.M.F) :
    Tendsto (fun n => defect y y' (x n)) 𝒰 (𝓝 (defect (E.i.convexMeasureDef_370 y) (E.i.convexMeasureDef_370 y') (E.U.lim x))) :=
  ((E.tendsto_eq_lem_48 hx y).add (E.tendsto_eq_lem_48 hx y')).neg
theorem tendsto_eq_lem_94 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).convex_measure_le_lem_8 A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).convex_measure_le_lem_8 A))) := by
  rw [← E.U.tensor_liouville_eq_lem_176 (fun _ => S.src.one) A hx]
  exact E.U.tendsto_eq_lem_554 (fun _ => S.src.one) hx (CoreArithmeticNs236.convex_measure_le_lem_8 x A)
end TensorLiouvilleUltraNs2
end Ultra
variable [IsAlgClosed K]
theorem tendsto_eq_of_zmod_lem_8 {N : I → ConvexMeasureNs826.{0} K} {Ω} (U : TensorLiouvilleNs96 𝒰 N Ω) (h : ∀ i, (N i).mass_2 = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, CoreArithmeticNs236 𝒰 (z s)) :
    Tendsto (fun i => zmodDef_400 fun s => z s i) 𝒰 (𝓝 (zmodDef_400 fun s => U.lim (z s))) := by
  obtain ⟨V, -, hV⟩ := U.tensor_liouville_eq_lem_674 h
  have hy : ∀ v ∈ Finset.univ.map (linear_recurrence_le_lem (K := K) p), ConvexMeasureNs2026.TensorLiouvilleNs82 𝒰 (z (Function.invFun (linear_recurrence_le_lem p) v)) :=
    fun _ _ => hz _
  have ht := tensor_liouville_eq_lem_26 p _ OnePoint.infty (fun i => (h i).le) _ hy
  have e := tensor_liouville_eq_lem_836 p _ OnePoint.infty V (fun i => (h i).le) _ hy
  simp only [fun s => hV _ (hz s), hV _ ht] at e
  simpa only [zmodDef_400, zmodZmodDef_176, e] using U.tendsto_eq_lem_524 h ht
variable {S T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)} (E : TensorLiouvilleUltraNs2 𝒰 S T) {X : ConvexMeasureNs34 S.src.a} {ε : I → ℝ}
open ConvexMeasureHomNs
omit [IsAlgClosed K] in
private theorem TensorLiouvilleUltraNs.tensor_liouville_eq_lem_202 {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} {η : ℝ} (Φ : TensorLiouvilleUltraNs X η)
    {j} (hj : j ≠ 0) : (Φ.H j).schemes_curves_eq_lem_2 = Φ.H₀.schemes_curves_eq_lem_2 := by
  obtain ⟨g, rfl⟩ := ConvexMeasureNs1874.artin_galois_eq_lem_5160 hj
  rw [← Φ.prop_fld_2368 g _ (matrix_linear_ne_zero_lem 0)]
  exact ConvexMeasureNs826.convex_measure_eq_lem_1608 _ _ _
omit [IsAlgClosed K] in
private theorem tensor_liouville_eq_of_tendsto_lem_26 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, TensorLiouvilleUltraNs X (ε n)) {j} (hj : j ≠ 0) :
    CoreArithmeticNs236 𝒰 fun n => (Φ n).H j := by
  refine CoreArithmeticNs236.convex_measure_ne_zero_lem_122 (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => TensorLiouvilleUltraNs.tensor_liouville_eq_lem_202 (Φ n) hj
  refine (CoreArithmeticNs236.const (𝒰 := 𝒰) X.convexMeasureDef_654 (δ / 2) (half_pos hδ)).imp fun A hA => ?_
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem TensorLiouvilleUltraNs.tensor_liouville_eq_of_tendsto_lem_20 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, TensorLiouvilleUltraNs X (ε n)) :
    ∃ Φ' : TensorLiouvilleUltraNs (X.convexMeasureDef_358 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.mass_2 = 1 := fun _ => S.src.one
  have t₀ := tensor_liouville_eq_of_tendsto_lem_26 hε Φ (matrix_linear_ne_zero_lem (p := p) 0)
  have hz := fun s =>
    E.tensor_liouville_eq_lem_256 (tensor_liouville_eq_of_tendsto_lem_26 hε Φ (matrix_linear_ne_zero_of_zmod_lem_20 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    prop_fld_2368 g j hj := by
      rw [E.tensor_liouville_eq_lem_812 _ (tensor_liouville_eq_of_tendsto_lem_26 hε Φ hj)]
      exact congrArg E.U.lim (funext fun n => (Φ n).prop_fld_2368 g j hj)
    convex_measure_ne_zero_lem_106 c j hc := congrArg E.U.lim (funext fun n => (Φ n).convex_measure_ne_zero_lem_106 c j hc)
    tail A := by
      rw [convex_measure_eq_lem_2834, prime_zmod_eq_lem_6, add_zero]
      exact le_of_tendsto_of_tendsto' (E.tendsto_eq_lem_94 t₀ A)
        (by simpa using tendsto_const_nhds.add hε) fun n => (Φ n).tail A
    norm := by
      rw [convex_measure_eq_lem_2834, convex_measure_eq_lem_1536]
      exact le_of_tendsto_of_tendsto' (((E.U.tendsto_eq_lem_524 one t₀).sub_const _).abs) hε
        fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_eventually_lem_26 one t₀).abs hε fun n => (Φ n).mean
    abs_le_lem_984 i hi := le_of_tendsto_of_tendsto' (E.tendsto_eq_lem_444 t₀ (X.f i) (X.h i)) hε
      fun n => (Φ n).abs_le_lem_984 i hi
    abs_le_fld := by
      have := (((E.tendsto_eq_lem_48 t₀ (X.f 0)).add (E.tendsto_eq_lem_48 t₀ (X.f 1))).sub_const
        ((p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2)).abs
      rw [show (X.convexMeasureDef_358 E.i).f 0 = E.i.convexMeasureDef_370 (X.f 0) from rfl, convex_measure_eq_lem_1536]
      exact le_of_tendsto_of_tendsto' this hε fun n => (Φ n).abs_le_fld
    CombinatoricsGraphNs350 := by
      have key := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((tendsto_eq_of_zmod_lem_8 E.U one _ fun s => (hz s).1).pow 2).add hε) fun n => (Φ n).CombinatoricsGraphNs350
      simp only [fun s => (hz s).2, artin_galois_eq_zero_of_mvpoly_poly_lem_26] at key
      rw [zmod_eq_lem_676]
      simpa only [ConvexMeasureNs34.f, ConvexMeasureNs34.h, convex_measure_eq_lem_7578, convex_measure_eq_lem_6004, convex_measure_eq_lem_1536] using key }, fun _ => rfl⟩
theorem TensorLiouvilleUltraNs.tendsto_eq_lem_416 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, TensorLiouvilleUltraNs X (ε n)) :
    ∃ Φ' : TensorLiouvilleUltraNs (X.convexMeasureDef_358 E.i) 0,
      (CoreArithmeticNs236 𝒰 (fun n => (Φ n).matrixLinearDef_486) ∧ Φ'.matrixLinearDef_486 = E.U.lim fun n => (Φ n).matrixLinearDef_486) ∧
      (CoreArithmeticNs236 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).ConvexMeasureNs1696 G (ε n)) → Φ'.ConvexMeasureNs1696 (G.convexMeasureDef_358 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).MatrixLinearProductsNs (ε n) Z) → Φ'.MatrixLinearProductsNs 0 (E.i.convexMeasureDef_370 Z)) ∧
      ∀ Y, (∀ n, (Φ n).ConvexMeasureNs106 (ε n) Y) → Φ'.ConvexMeasureNs106 0 (Y.convexMeasureDef_358 E.i) := by
  obtain ⟨Φ', h_step_hyp_48670⟩ := TensorLiouvilleUltraNs.tensor_liouville_eq_of_tendsto_lem_20 E hε Φ
  have t₀ := tensor_liouville_eq_of_tendsto_lem_26 hε Φ (matrix_linear_ne_zero_lem (p := p) 0)
  have h_step_hyp_334 : Φ'.H₀ = E.U.lim fun n => (Φ n).H₀ := h_step_hyp_48670 _
  have tb := E.U.tensor_liouville_eq_lem_32 (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) t₀
    (fun n => (Φ n).convex_measure_eq_lem_6174)
    (fun k n => TensorLiouvilleUltraNs.tensor_liouville_eq_lem_202 (Φ n) (matrix_linear_ne_zero_lem k)) (by simp only [← h_step_hyp_48670]; exact Φ'.convex_measure_eq_lem_6174)
  have hb := E.tensor_liouville_eq_lem_256 tb.1 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  have hs := E.tensor_liouville_eq_lem_256 t₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hb.1, ?_⟩, ⟨hs.1, ?_⟩, fun G hG i hi => ?_, fun Z IsConvexMeasureExistsPred82 hk => ?_, fun Y hY hk => ?_⟩
  · simp only [← h_step_hyp_48670] at tb
    simp only [TensorLiouvilleUltraNs.matrixLinearDef_486, TensorLiouvilleUltraNs.b]
    rw [hb.2, tb.2, artin_galois_eq_zero_of_mvpoly_poly_lem_26]
    rfl
  · simp only [TensorLiouvilleUltraNs.sig, hs.2, artin_galois_eq_zero_of_mvpoly_poly_lem_26, convex_measure_eq_lem_658, h_step_hyp_334]
  · rw [h_step_hyp_334]
    exact le_of_tendsto_of_tendsto' (E.tendsto_eq_lem_444 t₀ _ _) hε fun n => hG n i hi
  · have hk' : X.IsMatrixLinearEqPred1266 0 Z := (convex_measure_prop_lem_716 E.i.hom (E.i.matrixLinearDef_900 Unit)).1 hk
    simp only [convex_measure_eq_lem_7578, convex_measure_eq_lem_1532, convex_measure_eq_lem_1536, h_step_hyp_334]
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hε.mul_const _))
      (E.tendsto_eq_lem_48 t₀ Z) fun n => IsConvexMeasureExistsPred82 n hk'
  · have hk' : X.IsMatrixLinearEqPred1266 0 (Y.f 0) := (convex_measure_prop_lem_716 E.i.hom (E.i.matrixLinearDef_900 Unit)).1 hk
    simp only [zmod_eq_lem_676, ConvexMeasureNs34.f, ConvexMeasureNs34.h, convex_measure_eq_lem_7578, convex_measure_eq_lem_6004, ← convex_measure_eq_lem_1314, convex_measure_eq_lem_1536, h_step_hyp_334]
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (𝒰 : Filter I))) ?_ fun n => hY n hk'
    exact ((tendsto_const_nhds.add ((E.tendsto_eq_lem_48 t₀ _).const_mul _)).add
      tendsto_const_nhds).add (hε.mul_const _)
end PlacedTensorLiouville.MatrixLinearNs370
