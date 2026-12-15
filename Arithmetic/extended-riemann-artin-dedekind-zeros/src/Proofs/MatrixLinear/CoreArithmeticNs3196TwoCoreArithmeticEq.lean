module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs34Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3196CoreArithmeticNePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3196
open CoreArithmeticNs3666 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K}
variable {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} {X Y : ConvexMeasureNs34 a}

theorem core_arithmetic_eq_lem_14476 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.convexMeasureDef_370 g (t • x) = t • a.convexMeasureDef_370 g x := convex_measure_eq_zero_lem_1064 _ _ t x

theorem core_arithmetic_eq_lem_24402 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) (x y : M.F) :
    a.convexMeasureDef_370 g (x ⊞₂ y) = a.convexMeasureDef_370 g x ⊞₂ a.convexMeasureDef_370 g y := convex_measure_eq_lem_1150 _ _ x y

theorem cont_exists_lem_12 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) : Continuous (a.convexMeasureDef_370 g) :=
  (convex_measure_eq_lem_5174 _ _).continuous

theorem core_arithmetic_eq_lem_13310 {v : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (h : φ v ≠ 0) :
    ∃ g : MatrixLinearNs2728 p, ∀ X : ConvexMeasureNs34 a, X.F v = a.convexMeasureDef_370 g (X.f 0) ∧ X.H φ = a.convexMeasureDef_370 g (X.h 0) := by
  obtain ⟨g, core_arithmetic_eq_lem_15176, hg⟩ := core_arithmetic_eq_lem_19906 hφ h
  refine ⟨g, fun X => ⟨?_, ?_⟩⟩
  · rw [← core_arithmetic_eq_lem_15176]; exact (X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0)).symm
  · rw [← X.convex_measure_ne_zero_lem_106 _ φ (inv_ne_zero h), ← hg]; exact (X.prop_fld_2368 g _ (convex_measure_eq_lem_5268 0)).symm

theorem core_arithmetic_ne_zero_lem_466 (i : ℕ) : IsZmodEventuallyPred p i (e p i) ≠ 0 := by simp

theorem core_arithmetic_eq_lem_16966 (X : ConvexMeasureNs34 a) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (X.f i) (X.h i) :=
  X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (core_arithmetic_ne_zero_lem_466 i)

theorem abs_lt_lem_34 (h : ConvexMeasureNs92 X Y) (i j : ℕ) : Y.IsMatrixLinearEqPred1266 i (X.f j) :=
  h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (core_arithmetic_ne_zero_lem_466 i) (matrix_linear_ne_zero_lem j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij]))

theorem abs_eq_zero_lem_130 (h : ConvexMeasureNs92 X Y) (i j : ℕ) : Y.IsMatrixLinearEqPred1266 i (X.h j) :=
  h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) (core_arithmetic_ne_zero_lem_466 i) (convex_measure_eq_lem_5268 j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij.symm]))

theorem core_arithmetic_eq_zero_lem_464 (h : ConvexMeasureNs92 X Y) {i j : ℕ} (hij : i ≠ j) : tensorLiouvilleDef_126 (X.f i) (Y.h j) = 0 := by
  rw [h.integral_eq_lem_466 (convex_measure_eq_lem_5268 j) (matrix_linear_ne_zero_lem i)]; simp [hij.symm]

theorem core_arithmetic_eq_zero_lem_578 (h : ConvexMeasureNs92 X Y) {i j : ℕ} (hij : i ≠ j) : tensorLiouvilleDef_126 (X.h i) (Y.f j) = 0 := by
  rw [convex_measure_eq_lem_500, h.symm.integral_eq_lem_466 (convex_measure_eq_lem_5268 i) (matrix_linear_ne_zero_lem j)]; simp [hij]

theorem core_arithmetic_eq_zero_lem_212 (h : ConvexMeasureNs92 X Y) {i j : ℕ} (hij : i ≠ j) : tensorLiouvilleDef_126 (X.f i) (Y.f j) = 0 :=
  h.matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij] using congrArg (IsZmodEventuallyPred p i) hst,
      by simpa [hij.symm] using congrArg (IsZmodEventuallyPred p j) hst⟩

theorem core_arithmetic_eq_zero_lem_766 (h : ConvexMeasureNs92 X Y) {i j : ℕ} (hij : i ≠ j) : tensorLiouvilleDef_126 (X.h i) (Y.h j) = 0 :=
  h.matrix_linear_eq_zero_of_lin_indep_zmod_lem (convex_measure_eq_lem_5268 i) (convex_measure_eq_lem_5268 j) <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij.symm] using LinearMap.congr_fun hst (e p i),
      by simpa [hij] using LinearMap.congr_fun hst (e p j)⟩

section Two
variable {L : Type*} [CoreArithmeticExtendNs4 L] {n n' m m' x y : FilteredRingGrading L} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hm : FilteredRingGrading.ConvexMeasureShiftNs m m')
  (mvpolyPolySumDef_62 : FilteredRingGrading.WittSubspacePointsNs4 m m' n) (IsCombinatoricsGraphLePred60 : FilteredRingGrading.WittSubspacePointsNs4 n n' x) (ny : FilteredRingGrading.WittSubspacePointsNs4 n n' y) (IsMatrixLinearLePred76 : FilteredRingGrading.WittSubspacePointsNs4 m m' x)
  (my : FilteredRingGrading.WittSubspacePointsNs4 m m' y)
include hn hm mvpolyPolySumDef_62 IsCombinatoricsGraphLePred60 ny IsMatrixLinearLePred76 my
theorem core_arithmetic_eq_zero_lem_778 : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [convex_measure_eq_lem_5090 (n ⊞₂ m), convex_measure_eq_lem_5090 n x, convex_measure_eq_lem_5090 m y]
  exact (ConvexMeasureNs1122.convex_measure_eq_lem_4540 hn hm (hn.matrix_linear_eq_of_matrix_lem_4 IsCombinatoricsGraphLePred60) (hn.matrix_linear_eq_of_matrix_lem_4 ny) (hm.matrix_linear_eq_of_matrix_lem_4 IsMatrixLinearLePred76) (hm.matrix_linear_eq_of_matrix_lem_4 my) (hm.matrix_linear_eq_of_matrix_lem_4 mvpolyPolySumDef_62)).symm

theorem core_arithmetic_eq_zero_lem_198 (h₁ : tensorLiouvilleDef_126 n x = 0) (h₂ : tensorLiouvilleDef_126 n y = 0) (h₃ : tensorLiouvilleDef_126 m x = 0)
    (h₄ : tensorLiouvilleDef_126 m y = 0) : tensorLiouvilleDef_126 (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [convex_measure_eq_lem_500, hm.convex_measure_le_lem_3684 mvpolyPolySumDef_62 (hm.convex_measure_eq_lem_6714 IsMatrixLinearLePred76 my), convex_measure_eq_lem_500 _ n, convex_measure_eq_lem_500 _ m,
    hn.convex_measure_eq_lem_5946 IsCombinatoricsGraphLePred60 ny, hm.convex_measure_eq_lem_5946 IsMatrixLinearLePred76 my, h₁, h₂, h₃, h₄, add_zero, add_zero]
end Two

theorem core_arithmetic_eq_lem_2620 (h : ConvexMeasureNs92 X Y) {u v : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ)
    (hu : φ u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) (h₀ : φ v = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) := by
  have k := fun {Z W : ConvexMeasureNs34 a} (c : ConvexMeasureNs92 Z W) => c.matrix_linear_prop_of_zmod_lem_18 hφ hu core_arithmetic_eq_lem_15176 (.inl h₀)
  exact core_arithmetic_eq_zero_lem_778 (X.matrix_linear_eq_zero_lem_88 hφ hu) (Y.matrix_linear_eq_zero_lem_88 hφ hu) (h.matrix_linear_prop_of_zmod_lem_18 hφ hu (fun e => hu (by simp [e]))
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.matrix_linear_eq_lem_12230) (k h.symm) (k h) (k Y.matrix_linear_eq_lem_12230)

theorem core_arithmetic_eq_lem_8586 (h : ConvexMeasureNs92 X Y) {u : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ)
    (hu : φ u ≠ 0) (hψ : MatrixLinearNs2146 p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) := by
  have k := fun {Z W : ConvexMeasureNs34 a} (c : ConvexMeasureNs92 Z W) => (c.matrix_linear_prop_of_zmod_lem_30 hφ hu hψ (.inl h₀)).symm
  exact core_arithmetic_eq_zero_lem_778 (X.matrix_linear_eq_zero_lem_88 hφ hu).symm (Y.matrix_linear_eq_zero_lem_88 hφ hu).symm (h.matrix_linear_prop_of_zmod_lem_30 hφ hu hφ
    (.inr ⟨1, (one_smul _ _).symm⟩)).symm (k X.matrix_linear_eq_lem_12230) (k h.symm) (k h) (k Y.matrix_linear_eq_lem_12230)

theorem core_arithmetic_eq_lem_13936 (h : ConvexMeasureNs92 X Y) {u : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (hu : u ≠ 0)
    (hψ : MatrixLinearNs2146 p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_300 hu
  have hφ := convex_measure_eq_lem_5268 (p := p) i
  have k := fun {Z W : ConvexMeasureNs34 a} (c : ConvexMeasureNs92 Z W) => c.matrix_linear_prop_of_zmod_lem_30 hφ hi hψ (.inl h₀)
  exact core_arithmetic_eq_zero_lem_778 (X.matrix_linear_eq_zero_lem_88 hφ hi) (Y.matrix_linear_eq_zero_lem_88 hφ hi) (h.matrix_linear_prop_of_zmod_lem_18 hφ hi hu
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.matrix_linear_eq_lem_12230) (k h.symm) (k h) (k Y.matrix_linear_eq_lem_12230)

theorem core_arithmetic_ne_zero_lem_806 (h : ConvexMeasureNs92 X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_124 Y.matrix_linear_eq_lem_3368 h.2.1 h.symm.1

section ConvexMeasureNs2184
variable (d : ConvexMeasureNs552 a b) (hX : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (X.f 0)) (d.convexMeasureDef_370 (X.h 0)))
include hX
theorem core_arithmetic_prop_lem_3792 {v : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (h : φ v ≠ 0) :
    FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (X.F v)) (d.convexMeasureDef_370 (X.H φ)) := by
  obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_13310 (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.convex_measure_eq_lem_6662, d.convex_measure_eq_lem_6662]
  exact (convex_measure_eq_lem_2072 _ _).2 hX

theorem core_arithmetic_eq_lem_21252 {v : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : FilteredRingGrading.WittSubspacePointsNs4 (X.F v) (X.H φ) z) : d.convexMeasureDef_370 (z ⊞₂ X.F v) = d.convexMeasureDef_370 z ⊞₂ d.convexMeasureDef_370 (X.F v) :=
  convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 (convex_measure_eq_lem_402 d.toConvexMeasureNs2184 (core_arithmetic_prop_lem_3792 d hX hφ h) hz).2.1.le

theorem core_arithmetic_eq_lem_23264 {v : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : FilteredRingGrading.WittSubspacePointsNs4 (X.F v) (X.H φ) z) : d.convexMeasureDef_370 (z ⊞₂ X.H φ) = d.convexMeasureDef_370 z ⊞₂ d.convexMeasureDef_370 (X.H φ) :=
  convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 (convex_measure_eq_lem_402 d.toConvexMeasureNs2184 (core_arithmetic_prop_lem_3792 d hX hφ h).symm hz.symm).2.1.le
end ConvexMeasureNs2184

section MatrixLinearNs2860
variable {S : ℕ → ConvexMeasureNs34 a}
theorem core_arithmetic_eq_of_tendsto_lem_10 {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : ArtinGaloisStruct14 p}
    (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : ConvexMeasureNs34 a, X.f 0 = x → X.F v = y := by
  obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_13310 (a := a) (convex_measure_eq_lem_5268 _) (core_arithmetic_exists_lem_300 core_arithmetic_eq_lem_15176).choose_spec
  exact ⟨a.convexMeasureDef_370 g x, (((cont_exists_lem_12 a g).tendsto x).comp h).congr fun n => (hg (S n)).1.symm,
    fun X hX => by rw [(hg X).1, hX]⟩

theorem core_arithmetic_eq_of_tendsto_lem_14 {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : PolynomialRingsNs232 p}
    (hφ : MatrixLinearNs2146 p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : ConvexMeasureNs34 a, X.h 0 = x → X.H φ = y := by
  obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_13310 (a := a) hφ (core_arithmetic_exists_lem_1314 hφ).choose_spec
  exact ⟨a.convexMeasureDef_370 g x, (((cont_exists_lem_12 a g).tendsto x).comp h).congr fun n => (hg (S n)).2.symm,
    fun X hX => by rw [(hg X).2, hX]⟩

theorem core_arithmetic_prop_of_tendsto_lem_10 (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, ConvexMeasureNs92 (S n) Y) :
    ConvexMeasureNs92 X Y := by
  have closed : IsClosed {z | Y.IsMatrixLinearEqPred1266 0 z} := by
    simp only [IsMatrixLinearEqPred1266, Y.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44]; exact closed_abs_eq_zero_lem_2 _ _
  obtain ⟨y, hy, hX⟩ := core_arithmetic_eq_of_tendsto_lem_10 hf (matrix_linear_ne_zero_lem 1)
  obtain ⟨y', hy', hX'⟩ := core_arithmetic_eq_of_tendsto_lem_14 hh (convex_measure_eq_lem_5268 1)
  have k₃ := closed.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1)
  have k₄ := closed.mem_of_tendsto hy' (.of_forall fun n => (h n).2.2.2)
  rw [← hX X rfl] at k₃; rw [← hX' X rfl] at k₄
  exact ⟨closed.mem_of_tendsto hf (.of_forall fun n => (h n).1),
    closed.mem_of_tendsto hh (.of_forall fun n => (h n).2.1), k₃, k₄⟩
end MatrixLinearNs2860
section Cont
variable {E : Type*} [MetricSpace E] [CoreArithmeticNs3666 E] {x y : ℕ → E} {x' y' : E}
theorem tendsto_eq_lem_540 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => tensorLiouvilleDef_126 (x n) (y n)) atTop (𝓝 (tensorLiouvilleDef_126 x' y')) := by
  have hc : Continuous fun q : E × E => tensorLiouvilleDef_126 q.1 q.2 := by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop
  exact ((hc.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)

theorem core_arithmetic_eq_zero_of_tendsto_lem (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y'))
    (h : ∀ n, tensorLiouvilleDef_126 (x n) (y n) = 0) : tensorLiouvilleDef_126 x' y' = 0 :=
  tendsto_nhds_unique (tendsto_eq_lem_540 hx hy) (by simp only [h]; exact tendsto_const_nhds)

theorem tendsto_eq_lem_238 [CoreArithmeticNs176 E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) :=
  ((convex_measure_le_of_cont_lem_2.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)
end Cont

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3196
