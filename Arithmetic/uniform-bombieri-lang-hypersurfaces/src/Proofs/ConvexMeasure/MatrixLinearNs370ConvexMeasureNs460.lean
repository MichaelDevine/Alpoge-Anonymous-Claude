module

public import Proofs.TensorLiouville.MatrixLinearNs370TensorLiouvilleExists
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs554
import Proofs.ConvexMeasure.ConvexMeasureNs1874ActionConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs468ConvexMeasureEqPart3
import Proofs.ConvexMeasure.ConvexMeasureNs468ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs468ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs468ConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34
namespace ConvexMeasureNs860
variable (σ : ConvexMeasureNs860 K p)
def ConvexMeasureNs460 (G : ConvexMeasureNs34 σ.S.src.a) : Prop := ∃ (γ : ConvexMeasureNs884 (p := p)) (C : ℝ≥0), σ.ConvexMeasureNs74 G γ ∧ Le G (C • σ.X)
theorem convex_measure_eq_lem_5014 : σ.ConvexMeasureNs460 σ.X :=
  ⟨.const 1, 1, by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using σ.convex_measure_eq_lem_6258 1, by rw [ConvexMeasureNs34.convex_measure_eq_lem_98]; exact Le.core_arithmetic_eq_lem_114 _⟩
theorem ConvexMeasureNs460.push {σ : ConvexMeasureNs860 K p} {G} (h : σ.ConvexMeasureNs460 G) {T} (E : Ext σ.S T) : (σ.push E).ConvexMeasureNs460 (G.convexMeasureDef_358 E.i) :=
  let ⟨γ, C, convex_measure_prop_lem_1812, le⟩ := h
  ⟨γ, C, convex_measure_prop_lem_1812.push E, convex_measure_eq_lem_7336 E.i C σ.X ▸ le.convexMeasureDef_358 E.i⟩
theorem ConvexMeasureNs460.det_sum_exists_lem {σ : ConvexMeasureNs860 K p} {G} (h : σ.ConvexMeasureNs460 G) : σ.det_sum_exists_lem.ConvexMeasureNs460 G.det_sum_exists_lem :=
  let ⟨γ, C, convex_measure_prop_lem_1812, le⟩ := h
  ⟨γ, C, convex_measure_prop_lem_1812.det_sum_exists_lem, convex_measure_eq_lem_4168 C σ.X ▸ le.det_sum_exists_lem⟩
omit [IsAlgClosed K] in
private theorem ConvexMeasureNs460.convex_measure_eq_lem_100 {σ : ConvexMeasureNs860 K p} {G} (h : σ.ConvexMeasureNs460 G) : ConvexMeasureNs92 σ.X G :=
  let ⟨_, _, convex_measure_prop_lem_1812, _⟩ := h
  convex_measure_prop_lem_1812.compat
private theorem convex_measure_exists_lem_436 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (Φ : TensorLiouvilleUltraNs (l • σ.X.convexMeasureDef_358 E.i) 0), Φ.CoreArithmeticNs3170 E.i ∧
      T.d.convexMeasureDef_370 Φ.matrixLinearDef_486 = (σ.push E).B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0 ∧
      ∀ G, σ.ConvexMeasureNs460 G → Φ.ConvexMeasureNs1696 (G.convexMeasureDef_358 E.i) 0 := by
  obtain ⟨T, E, Φ, good, core_arithmetic_eq_of_matrix_lem_476⟩ := σ.tensor_liouville_exists_lem_66 hl
  refine ⟨T, E, ?_⟩
  rw [← convex_measure_eq_lem_7336]
  exact ⟨Φ, good, core_arithmetic_eq_of_matrix_lem_476, fun G ⟨_, _, convex_measure_prop_lem_1812, le⟩ => σ.tensor_liouville_prop_lem_30 hl convex_measure_prop_lem_1812 le E.i Φ good⟩
theorem convex_measure_ne_zero_lem_202 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.convexMeasureDef_370 u = (σ.push E).B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primePrimeDef_36 (ConvexMeasureNs884.const l).primeDef_106 0 ∧
      (∀ g, T.src.a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) u = u) ∧ (σ.X.convexMeasureDef_358 E.i).IsMatrixLinearEqPred1266 0 u ∧
      (∀ G, σ.ConvexMeasureNs460 G → (G.convexMeasureDef_358 E.i).IsMatrixLinearEqPred1266 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, IsZmodEventuallyPred p 2 v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, core_arithmetic_eq_of_matrix_lem_476, abs_le_lem_984⟩ := σ.det_sum_exists_lem.convex_measure_exists_lem_436 (l := l) (by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_4786])
  have f_eq : ∀ (G : ConvexMeasureNs34 σ.S.src.a) i, (G.det_sum_exists_lem.convexMeasureDef_358 E.i).f i = (G.convexMeasureDef_358 E.convexMeasureDef_28.i).h i :=
    fun G i => congrArg E.i.convexMeasureDef_370 (G.convex_measure_eq_lem_1302 i)
  have h_eq : ∀ (G : ConvexMeasureNs34 σ.S.src.a) i, (G.det_sum_exists_lem.convexMeasureDef_358 E.i).h i = (G.convexMeasureDef_358 E.convexMeasureDef_28.i).f i :=
    fun G i => congrArg E.i.convexMeasureDef_370 (G.convex_measure_eq_lem_6280 i)
  refine ⟨T.tensor_liouville_le_lem_2 (tau_2 p), E.convexMeasureDef_28, Φ.matrixLinearDef_486, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine core_arithmetic_eq_of_matrix_lem_476.trans ((convex_measure_eq_lem_5090 _ _).trans ?_)
    simp only [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.convex_measure_eq_lem_3480, ConvexMeasureNs1978.convex_measure_eq_lem_6312]
    exact congrArg₂ _ (congrArg E.i'.convexMeasureDef_370 (convex_measure_eq_lem_6280 _ 0)) (congrArg E.i'.convexMeasureDef_370 (convex_measure_eq_lem_1302 _ 0))
  · exact (congrArg (T.src.a.convexMeasureDef_370 · Φ.matrixLinearDef_486) (matrix_linear_mem_lem_2100 matrixLinearDef_636 g)).trans (Φ.convex_measure_exists_lem_472 _)
  · have o := ConvexMeasureNs1874.core_arithmetic_eq_lem_16966 (σ.X.det_sum_exists_lem.convexMeasureDef_358 E.i) 0
    have h := o.convex_measure_eq_lem_6714 (TensorLiouvilleUltraNs.ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ (abs_le_lem_984 _ σ.convex_measure_eq_lem_5014.det_sum_exists_lem)).1
      (o.convex_measure_eq_lem_3316 (o.convex_measure_eq_lem_3316 o.convex_measure_eq_lem_1652 l) (((p : ℝ≥0) + 1) / 2))
    rw [IsMatrixLinearEqPred1266, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : ConvexMeasureNs92 (l • σ.X.det_sum_exists_lem.convexMeasureDef_358 E.i) (G.det_sum_exists_lem.convexMeasureDef_358 E.i) := by
      simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using ((convex_measure_iff_lem_234 E.i).2 hG.det_sum_exists_lem.convex_measure_eq_lem_100).smul l 1
    rw [IsMatrixLinearEqPred1266, ← f_eq, ← h_eq]
    exact (Φ.convex_measure_prop_lem_1568 hc (abs_le_lem_984 _ hG.det_sum_exists_lem 2 le_rfl) 0).2.symm
  · have h := ConvexMeasureNs468.convex_measure_le_lem_1042 Φ good (z := FilteredRingGrading.propIndicator A) ?_ fun v core_arithmetic_eq_lem_15176 h₂ => ?_
    · rwa [ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_5996] at h
    · rw [ConvexMeasureNs34.h, convex_measure_eq_lem_880, convex_measure_eq_lem_5064, convex_measure_eq_lem_6004, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_2520, ← ConvexMeasureNs34.h, convex_measure_eq_lem_6280,
        (ConvexMeasureNs468.convex_measure_eq_zero_lem_60 σ.X hA (matrix_linear_ne_zero_lem 0) (by simp)).1, mul_zero]
    · rw [convex_measure_eq_lem_4114, convex_measure_eq_lem_5064, convex_measure_eq_lem_7578, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_2520, convex_measure_eq_lem_6536, (ConvexMeasureNs468.convex_measure_eq_zero_lem_60 σ.X hA core_arithmetic_eq_lem_15176 h₂).2,
        mul_zero]
theorem convex_measure_exists_lem_126 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (Q : MatrixLinearNs2836 T.src.a),
      (∀ v ≠ 0, T.d.convexMeasureDef_370 (Q.F v) = ((σ.push E).B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).F v) ∧
      (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (Q.F (e p 0)) ^ 2 ≤ zmodDef_400 (fun s => Q.F (absZmodDef_34 s)) ^ 2 ∧
      (∀ G, σ.ConvexMeasureNs460 G → Q.ConvexMeasureNs1696 (G.convexMeasureDef_358 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, IsZmodEventuallyPred p 1 v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := log_sum_ne_zero_lem matrixLinearDef_636 σ.S
  obtain ⟨T₁, E₁, u, sumProdDef_16, fixed, kX, h_step_hyp_8276, pos⟩ := (σ.push sh.E).convex_measure_ne_zero_lem_202 (l := l) (by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_5440])
  obtain ⟨T₂, E₂, Φ, good, matrixLinearDef_486, abs_le_lem_984⟩ := ((σ.push sh.E).push E₁).convex_measure_exists_lem_436 (l := l)
    (by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_5440, ConvexMeasureNs1978.convex_measure_eq_lem_5440])
  have link : ConvexMeasureNs468.CoreArithmeticNs2200 (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.convexMeasureDef_370 u) := by
    refine ⟨by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_5440, ConvexMeasureNs1978.convex_measure_eq_lem_5440, ConvexMeasureNs1978.convex_measure_eq_lem_5440], matrixLinearDef_486, ?_, fun g => ?_,
      (convex_measure_prop_lem_716 _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ sumProdDef_16).trans ((convex_measure_eq_lem_1150 _ _ _ _).trans ?_))
      simp only [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.convex_measure_eq_lem_3480]
      rfl
    · exact (E₂.i.convex_measure_eq_lem_6662 _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.convex_measure_exists_lem_126
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).tensor_liouville_le_lem_2 _)).trans E₃, Q, fun v core_arithmetic_eq_lem_15176 => ?_, star, fun G ideal_mem_lem_52 => ?_,
    fun A hA => ?_⟩
  · rw [line v core_arithmetic_eq_lem_15176]
    simp only [ConvexMeasureNs1978.convex_measure_eq_lem_3480]
    exact congrArg (fun x => E₃.i'.convexMeasureDef_370 (E₂.i'.convexMeasureDef_370 (E₁.i'.convexMeasureDef_370 x))) ((sh.convex_measure_ne_zero_lem_22 _).F core_arithmetic_eq_lem_15176).symm
  · have h_eq_hyp_2098 := (ideal_mem_lem_52.push sh.E).push E₁
    have h := hG _ (h_eq_hyp_2098.push E₂).convex_measure_eq_lem_100 (abs_le_lem_984 _ h_eq_hyp_2098) ((convex_measure_prop_lem_716 _ _).2 (h_step_hyp_8276 _ (ideal_mem_lem_52.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.convexMeasureDef_370 (E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 x))
    have move (z) : FilteredRingGrading.WittSubspacePointsNs4 (j ((G.convexMeasureDef_358 sh.E'.i).f 0)) (j ((G.convexMeasureDef_358 sh.E'.i).h 0)) z =
        FilteredRingGrading.WittSubspacePointsNs4 (j (((G.convexMeasureDef_358 sh.E.i).tensor_liouville_le_lem_2 matrixLinearDef_636).f 0)) (j (((G.convexMeasureDef_358 sh.E.i).tensor_liouville_le_lem_2 matrixLinearDef_636).h 0)) z := by
      rw [(sh.sum_eq_lem_4 G).1, (sh.sum_eq_lem_4 G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.convex_measure_eq_lem_4796 σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v core_arithmetic_eq_lem_15176 h₂ => ConvexMeasureNs468.convex_measure_eq_zero_lem_60 (σ.X.convexMeasureDef_358 sh.E.i) hA₀ (v := v) core_arithmetic_eq_lem_15176 h₂
    have hF : ∀ v ≠ 0, IsZmodEventuallyPred p 2 v = 0 → tensorLiouvilleDef_126 (E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 (FilteredRingGrading.propIndicator A₀)))
        ((l • ((σ.X.convexMeasureDef_358 sh.E.i).convexMeasureDef_358 E₁.i).convexMeasureDef_358 E₂.i).F v) = 0 := fun v core_arithmetic_eq_lem_15176 h₂ => by
      rw [convex_measure_eq_lem_4114, convex_measure_eq_lem_5064, convex_measure_eq_lem_7578, convex_measure_eq_lem_7578]
      simp only [ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_2520]
      rw [(zero v core_arithmetic_eq_lem_15176 h₂).1, mul_zero]
    have hH : tensorLiouvilleDef_126 (E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 (FilteredRingGrading.propIndicator A₀))) ((l • ((σ.X.convexMeasureDef_358 sh.E.i).convexMeasureDef_358 E₁.i).convexMeasureDef_358 E₂.i).h 0) = 0 := by
      rw [ConvexMeasureNs34.h, convex_measure_eq_lem_880, convex_measure_eq_lem_5064, convex_measure_eq_lem_6004, convex_measure_eq_lem_6004]
      simp only [ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_2520]
      rw [← zmod_eq_lem_1004, (zero _ (matrix_linear_ne_zero_lem 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (matrix_linear_ne_zero_lem 0) (by simp)) hH (ConvexMeasureNs468.convex_measure_le_lem_1892 Φ good hH hF zero_ne_one) (ConvexMeasureNs468.convex_measure_le_lem_1042 Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((convex_measure_eq_lem_2520 _ _ _ _).trans (congrArg (tensorLiouvilleDef_126 · u) (convex_measure_eq_lem_5996 _ _ A₀))).symm)
    simp only [ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_5996] at h
    exact h
theorem convex_measure_exists_lem_98 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (P : ConvexMeasureNs34 T.src.a), (σ.push E).ConvexMeasureNs74 P (ConvexMeasureNs884.const l).primePrimeDef_2 ∧
      ConvexMeasureNs2172 (l • σ.X.convexMeasureDef_358 E.i) P ∧ ∀ G, σ.ConvexMeasureNs460 G → ConvexMeasureNs92 (G.convexMeasureDef_358 E.i) P := by
  set c : ConvexMeasureNs884 (p := p) := (ConvexMeasureNs884.const l).primePrimeDef_2
  obtain ⟨T₁, E₁, R, h_step_hyp_31776, -, h_step_hyp_9650, -⟩ := σ.det_sum_exists_lem.convex_measure_exists_lem_126 (l := l) (by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_4786])
  obtain ⟨T, E₂, Q, h_step_hyp_4324, star, h_step_hyp_32410, pos⟩ := (σ.push E₁.convexMeasureDef_28).convex_measure_exists_lem_126 (l := l) (by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_5440])
  obtain ⟨Q', hQ'⟩ := ConvexMeasureNs468.convex_measure_eq_lem_2646 R E₂.i.convexMeasureDef_28
  set τ := σ.push (E₁.convexMeasureDef_28.trans E₂)
  have convex_measure_ne_zero_lem_166 : τ.B.convex_measure_ne_zero_lem_166 c = ((σ.B.convex_measure_ne_zero_lem_166 c).convexMeasureDef_358 E₁.convexMeasureDef_28.i').convexMeasureDef_358 E₂.i' := (ConvexMeasureNs468.convex_measure_eq_lem_6186 σ _).convex_measure_ne_zero_lem_166 c
  have h_step_hyp_4222 : T.d.convexMeasureDef_370 (Q.F (e p 0)) = (τ.B.convex_measure_ne_zero_lem_166 c).f 0 := by
    rw [h_step_hyp_4324 _ (matrix_linear_ne_zero_lem 0), convex_measure_ne_zero_lem_166]
    simp only [ConvexMeasureNs1978.convex_measure_eq_lem_3480]
    rfl
  have h_step_hyp_20760 : ∀ i, T.d.convexMeasureDef_370 (Q'.F (e p i)) = (τ.B.convex_measure_ne_zero_lem_166 c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (h_step_hyp_31776 _ (matrix_linear_ne_zero_lem i))).trans ?_))
    simp only [convex_measure_ne_zero_lem_166, ConvexMeasureNs1978.convex_measure_eq_lem_3480, ConvexMeasureNs1978.convex_measure_eq_lem_6312]
    exact congrArg (fun x => E₂.i'.convexMeasureDef_370 (E₁.i'.convexMeasureDef_370 x)) (convex_measure_eq_lem_1302 _ i)
  have h_le_hyp_5584 : ∀ G, σ.ConvexMeasureNs460 G → ∀ i ≤ 1, (G.convexMeasureDef_358 E₁.convexMeasureDef_28.i).IsMatrixLinearEqPred1266 0 (R.F (e p i)) := fun G hG i hi => by
    have h := h_step_hyp_9650 _ hG.det_sum_exists_lem
    rw [MatrixLinearNs2836.ConvexMeasureNs1696, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, f, ConvexMeasureNs34.h, convex_measure_eq_lem_7578, convex_measure_eq_lem_6004, ← f, ← ConvexMeasureNs34.h, convex_measure_eq_lem_1302, convex_measure_eq_lem_6280] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (Q.F (e p 0)) (Q'.F (e p 0)) :=
    convex_measure_eq_lem_2786 T.d.toConvexMeasureNs2184 (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ FilteredRingGrading.ConvexMeasureShiftNs h_step_hyp_4222 (h_step_hyp_20760 0)).mpr (τ.B.convex_measure_ne_zero_lem_166 c).matrix_linear_eq_lem_3368)
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((convex_measure_le_lem_2206 T.d.toConvexMeasureNs2184 _ _).trans_eq ?_) ?_
    · exact (congrArg₂ tensorLiouvilleDef_126 h_step_hyp_4222 (h_step_hyp_20760 1)).trans (τ.B.convex_measure_ne_zero_lem_166 c).prop_fld_1788
    · rw [convex_measure_eq_lem_500, hQ']
      exact ConvexMeasureNs468.convex_measure_le_lem_382 Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ core_arithmetic_eq_lem_15176 hψ h =>
        ConvexMeasureNs468.convex_measure_prop_lem_1158 _ (ConvexMeasureNs468.convex_measure_eq_lem_4162 R) (h_le_hyp_5584 _ σ.convex_measure_eq_lem_5014 1 le_rfl) core_arithmetic_eq_lem_15176 hψ h t
  obtain ⟨P, hF, hH⟩ := convex_measure_eq_lem_3956 Q Q' matrix_linear_eq_lem_3368 matrix_linear_eq_zero_lem_1342
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [ConvexMeasureNs34.h, hH _ (convex_measure_eq_lem_5268 i), matrix_linear_eq_lem_8736]
  have compat : ∀ G, σ.ConvexMeasureNs460 G → ConvexMeasureNs92 (G.convexMeasureDef_358 (E₁.convexMeasureDef_28.trans E₂).i) P := fun G hG => by
    refine (convex_measure_prop_lem_1810 (fun i => hF _) hh (h_step_hyp_32410 _ (hG.push E₁.convexMeasureDef_28)) ?_).symm
    rw [MatrixLinearNs2836.ConvexMeasureNs1696, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, convex_measure_eq_lem_1302, convex_measure_eq_lem_6280, hQ', hQ']
    exact ⟨((convex_measure_prop_lem_716 _ _).2 (h_le_hyp_5584 G hG 0 zero_le_one)).symm, ((convex_measure_prop_lem_716 _ _).2 (h_le_hyp_5584 G hG 1 le_rfl)).symm⟩
  have convex_measure_prop_lem_1812 : τ.ConvexMeasureNs74 P c := ⟨compat _ σ.convex_measure_eq_lem_5014, by rw [← h_step_hyp_4222, f, hF], by rw [← h_step_hyp_20760, hh]⟩
  refine ⟨T, E₁.convexMeasureDef_28.trans E₂, P, convex_measure_prop_lem_1812, ConvexMeasureNs468.convex_measure_prop_lem_1262 (τ.convex_measure_eq_lem_6258 l) convex_measure_prop_lem_1812 ?_ ?_ (τ.B.convex_measure_eq_lem_4942 T.tgt.one _), compat⟩
  · simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using convex_measure_prop_lem_1812.compat.smul l 1
  · refine convex_measure_eq_lem_3484 T.src.one ?_
    simpa only [matrixLinearDef_20, convexMeasureDef_654, f, hF, zmodDef_400] using star
omit [IsAlgClosed K] in
private theorem ConvexMeasureNs460.over {σ τ : ConvexMeasureNs860 K p} {E : Ext σ.S τ.S} (o : ConvexMeasureNs468.Over σ τ E) {G} (h : σ.ConvexMeasureNs460 G) :
    τ.ConvexMeasureNs460 (G.convexMeasureDef_358 E.i) :=
  let ⟨γ, C, convex_measure_prop_lem_1812, le⟩ := h
  ⟨γ, C, o.convex_measure_prop_lem_1812 convex_measure_prop_lem_1812, o.X ▸ convex_measure_eq_lem_7336 E.i C σ.X ▸ le.convexMeasureDef_358 E.i⟩
private theorem convex_measure_exists_lem_172 (l : ℕ → ℝ≥0) (hl : ∀ n, IsPrimeAbsZmodEqZeroPred p σ.B.m (l n)) :
    ∃ (s : ℕ → ConvexMeasureNs860 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, ConvexMeasureNs34 (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, ConvexMeasureNs468.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).ConvexMeasureNs74 (P n) (ConvexMeasureNs884.const (l n)).primePrimeDef_2 ∧
        ConvexMeasureNs2172 (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).ConvexMeasureNs460 G → ConvexMeasureNs92 (G.convexMeasureDef_358 (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : ConvexMeasureNs860 K p // τ.B.m = σ.B.m}) => τ.1.convex_measure_exists_lem_98 (τ.2 ▸ hl n)
  let s : ℕ → {τ : ConvexMeasureNs860 K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.convex_measure_eq_lem_5440 τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨ConvexMeasureNs468.convex_measure_eq_lem_6186 _ _, hP n (s n)⟩⟩
private theorem convex_measure_exists_lem_196 (l : ℕ → ℝ≥0) (hl : ∀ n, IsPrimeAbsZmodEqZeroPred p σ.B.m (l n)) :
    ∃ (Ω : ConvexMeasureNs860 K p) (E : Ext σ.S Ω.S) (P : ℕ → ConvexMeasureNs34 Ω.S.src.a), ConvexMeasureNs468.Over σ Ω E ∧
      (∀ n, Ω.ConvexMeasureNs74 (P n) (ConvexMeasureNs884.const (l n)).primePrimeDef_2 ∧ ConvexMeasureNs2172 (l n • Ω.X) (P n)) ∧ ∀ m n, ConvexMeasureNs92 (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.convex_measure_exists_lem_172 l hl
  obtain ⟨Ω, L, lim, comm⟩ := ConvexMeasureNs468.convex_measure_exists_lem_368 s E fun n => (h n).1
  have ideal_mem_lem_52 : ∀ m n, m + 1 ≤ n → ∃ G, (s n).ConvexMeasureNs460 G ∧ G.convexMeasureDef_358 (L n).i = (P m).convexMeasureDef_358 (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        ConvexMeasureNs34.convex_measure_eq_lem_70 p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have supp_mem_fld : ∀ m n, m < n → ConvexMeasureNs92 ((P m).convexMeasureDef_358 (L (m + 1)).i) ((P n).convexMeasureDef_358 (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := ideal_mem_lem_52 m n hn
    rw [← e, ← comm]
    exact (convex_measure_iff_lem_234 _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).convexMeasureDef_358 (L (n + 1)).i, lim 0, fun n => ⟨(lim _).convex_measure_prop_lem_1812 (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← convex_measure_eq_lem_7336]
    exact (h n).2.2.1.convex_measure_prop_lem_1110 (s (n + 1)).S.src.one (convex_measure_eq_lem_382 _ _) (convex_measure_eq_lem_382 _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [supp_mem_fld m n hn, matrix_linear_eq_lem_12230 _, (supp_mem_fld n m hn).symm]
theorem convex_measure_exists_lem_362 : ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T), Nonempty (ConvexMeasureNs554 (σ.X.convexMeasureDef_358 E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := ConvexMeasureNs468.convex_measure_prop_lem_1828 (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.convex_measure_exists_lem_196 l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (ConvexMeasureNs468.convex_measure_prop_lem_1262 (h _).1 (h _).1 (compat _ _) (h _).2.injDef_56 ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.convex_measure_prop_lem_626 Ω.S.tgt.one h₀ h₁ h₂
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs370
