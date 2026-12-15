module

public import Proofs.ConvexMeasure.MatrixLinearNs370TendstoExists2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs554Part2
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs468ConvexMeasureEqPart6
import Proofs.ConvexMeasure.ConvexMeasureNs468ConvexMeasureEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs468ConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs468ConvexMeasureEqPart5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34
namespace ConvexMeasureNs860
variable (σ : ConvexMeasureNs860 K p)
def ConvexMeasureNs460 (G : ConvexMeasureNs34 σ.S.src.a) : Prop :=
  ∃ (γ : ConvexMeasureNs884 (p := p)) (C : ℝ≥0), σ.ConvexMeasureNs74 G γ ∧ Le G (C • σ.X)
theorem convex_measure_eq_lem_5014 : σ.ConvexMeasureNs460 σ.X := by
  have h := σ.convex_measure_eq_lem_6258 1
  rw [ConvexMeasureNs34.convex_measure_eq_lem_98] at h
  exact ⟨_, 1, h, by rw [ConvexMeasureNs34.convex_measure_eq_lem_98]; exact Le.core_arithmetic_eq_lem_114 _⟩
theorem ConvexMeasureNs460.push {σ : ConvexMeasureNs860 K p} {G} (h : σ.ConvexMeasureNs460 G) {T} (E : Ext σ.S T) :
    (σ.push E).ConvexMeasureNs460 (G.convexMeasureDef_358 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.push E, convex_measure_eq_lem_7336 E.i C σ.X ▸ hC.convexMeasureDef_358 E.i⟩
theorem ConvexMeasureNs460.det_sum_exists_lem {σ : ConvexMeasureNs860 K p} {G} (h : σ.ConvexMeasureNs460 G) : σ.det_sum_exists_lem.ConvexMeasureNs460 G.det_sum_exists_lem := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.det_sum_exists_lem, convex_measure_eq_lem_4168 C σ.X ▸ hC.det_sum_exists_lem⟩
omit [IsAlgClosed K] in
private theorem ConvexMeasureNs460.convex_measure_eq_lem_100 {σ : ConvexMeasureNs860 K p} {G} (h : σ.ConvexMeasureNs460 G) : ConvexMeasureNs92 σ.X G := by
  let ⟨_, _, hG, _⟩ := h
  exact hG.compat
private theorem convex_measure_exists_lem_436 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (Φ : TensorLiouvilleUltraNs (l • σ.X.convexMeasureDef_358 E.i) 0), Φ.CoreArithmeticNs3170 E.i ∧
      T.d.convexMeasureDef_370 Φ.matrixLinearDef_486 = (σ.push E).B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0 ∧
      ∀ G, σ.ConvexMeasureNs460 G → Φ.ConvexMeasureNs1696 (G.convexMeasureDef_358 E.i) 0 := by
  obtain ⟨T, E, Φ, good, core_arithmetic_eq_of_matrix_lem_476⟩ := σ.tensor_liouville_exists_lem_66 hl
  have abs_le_lem_984 : ∀ G, σ.ConvexMeasureNs460 G → Φ.ConvexMeasureNs1696 (G.convexMeasureDef_358 E.i) 0 := fun G ⟨_, _, hG, hC⟩ =>
    σ.tensor_liouville_prop_lem_30 hl hG hC E.i Φ good
  refine ⟨T, E, ?_⟩
  revert Φ
  rw [convex_measure_eq_lem_7336]
  exact fun Φ good core_arithmetic_eq_of_matrix_lem_476 abs_le_lem_984 => ⟨Φ, good, core_arithmetic_eq_of_matrix_lem_476, abs_le_lem_984⟩
private theorem convex_measure_eq_lem_706 {O O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} (i : ConvexMeasureNs142 O.a O'.a) (x y : O.M.F) :
    tensorLiouvilleDef_126 (i.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) = tensorLiouvilleDef_126 x y :=
  convex_measure_eq_lem_2520 _ _ x y
private theorem convex_measure_prop_lem_856 {O O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} (G : ConvexMeasureNs34 O.a)
    (i : ConvexMeasureNs142 (O.a.comp (tau_2 p)) O'.a) (j : ℕ) {z : O'.M.F} (h : (G.det_sum_exists_lem.convexMeasureDef_358 i).IsMatrixLinearEqPred1266 j z) :
    (G.convexMeasureDef_358 i.convexMeasureDef_28).IsMatrixLinearEqPred1266 j z :=
  ((congrArg₂ (FilteredRingGrading.WittSubspacePointsNs4 · · z) (congrArg i.convexMeasureDef_370 (convex_measure_eq_lem_1302 G j))
    (congrArg i.convexMeasureDef_370 (convex_measure_eq_lem_6280 G j))).mp h).symm
theorem convex_measure_ne_zero_lem_202 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.convexMeasureDef_370 u = (σ.push E).B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primePrimeDef_36 (ConvexMeasureNs884.const l).primeDef_106 0 ∧
      (∀ g, T.src.a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) u = u) ∧ (σ.X.convexMeasureDef_358 E.i).IsMatrixLinearEqPred1266 0 u ∧
      (∀ G, σ.ConvexMeasureNs460 G → (G.convexMeasureDef_358 E.i).IsMatrixLinearEqPred1266 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, IsZmodEventuallyPred p 2 v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (E.i.hom.app Unit A)) u := by
  have hl' : IsPrimeAbsZmodEqZeroPred p σ.det_sum_exists_lem.B.m l := by simpa using hl
  obtain ⟨T, E, Φ, good, core_arithmetic_eq_of_matrix_lem_476⟩ := σ.det_sum_exists_lem.tensor_liouville_exists_lem_66 hl'
  have key : ∀ G, σ.ConvexMeasureNs460 G → (G.det_sum_exists_lem.convexMeasureDef_358 E.i).IsMatrixLinearEqPred1266 0 Φ.matrixLinearDef_486 ∧ (G.det_sum_exists_lem.convexMeasureDef_358 E.i).IsMatrixLinearEqPred1266 1 Φ.matrixLinearDef_486 :=
    fun G hG => by
      obtain ⟨γ, C, hG, hC⟩ := hG.det_sum_exists_lem
      have hc : ConvexMeasureNs92 ((l • σ.det_sum_exists_lem.X).convexMeasureDef_358 E.i) (G.det_sum_exists_lem.convexMeasureDef_358 E.i) :=
        (convex_measure_iff_lem_234 E.i).2 (by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using hG.compat.smul l 1)
      have hk := σ.det_sum_exists_lem.tensor_liouville_prop_lem_30 hl' hG hC E.i Φ good
      exact ⟨(ConvexMeasureNs1874.core_arithmetic_eq_lem_16966 _ 0).convex_measure_eq_lem_6714 (TensorLiouvilleUltraNs.ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ hk).1
        ((ConvexMeasureNs1874.core_arithmetic_eq_lem_16966 _ 0).convex_measure_eq_lem_3316 hc.2.1 _), (Φ.convex_measure_prop_lem_1568 hc (hk 2 le_rfl) 0).2⟩
  refine ⟨T.tensor_liouville_le_lem_2 (tau_2 p), E.convexMeasureDef_28, Φ.matrixLinearDef_486, ?_, fun g => ?_,
    convex_measure_prop_lem_856 σ.X E.i 0 (key _ σ.convex_measure_eq_lem_5014).1,
    fun G hG => convex_measure_prop_lem_856 G E.i 1 (key G hG).2, fun A hA => ?_⟩
  · refine core_arithmetic_eq_of_matrix_lem_476.trans ?_
    simp only [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.convex_measure_eq_lem_3480, ConvexMeasureNs1978.convex_measure_eq_lem_6312]
    rw [convex_measure_eq_lem_5090]
    exact congrArg₂ (· ⊞₂ ·) (congrArg E.i'.convexMeasureDef_370 (convex_measure_eq_lem_6280 _ 0)) (congrArg E.i'.convexMeasureDef_370 (convex_measure_eq_lem_1302 _ 0))
  · change T.src.a.convexMeasureDef_370 (tau_2 p (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g)) Φ.matrixLinearDef_486 = Φ.matrixLinearDef_486
    rw [matrix_linear_mem_lem_2100]
    exact Φ.convex_measure_exists_lem_472 _
  · have h := ConvexMeasureNs468.convex_measure_le_lem_1042 Φ good (z := FilteredRingGrading.propIndicator A) (by
      show tensorLiouvilleDef_126 _ (E.i.convexMeasureDef_370 (l • σ.X.det_sum_exists_lem.h 0)) = 0
      rw [convex_measure_eq_lem_706, convex_measure_eq_lem_5064, convex_measure_eq_lem_6280]
      exact mul_eq_zero_of_right _ (ConvexMeasureNs468.convex_measure_eq_zero_lem_60 σ.X hA (matrix_linear_ne_zero_lem 0) (by simp)).1)
      fun v core_arithmetic_eq_lem_15176 h₂ => by
        show tensorLiouvilleDef_126 _ (E.i.convexMeasureDef_370 (l • σ.X.det_sum_exists_lem.F v)) = 0
        rw [convex_measure_eq_lem_706, convex_measure_eq_lem_5064]
        exact mul_eq_zero_of_right _ (ConvexMeasureNs468.convex_measure_eq_zero_lem_60 σ.X hA core_arithmetic_eq_lem_15176 h₂).2
    rwa [ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_5996] at h
private theorem convex_measure_prop_lem_392 {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {Q : MatrixLinearNs2836 a} {G G' : ConvexMeasureNs34 a}
    (h : Q.ConvexMeasureNs1696 G) (e : G'.Eqv G) : Q.ConvexMeasureNs1696 G' := by
  obtain ⟨e₁, e₂⟩ := e
  show FilteredRingGrading.WittSubspacePointsNs4 (G'.f 0) (G'.h 0) _ ∧ FilteredRingGrading.WittSubspacePointsNs4 (G'.f 0) (G'.h 0) _
  rw [e₁, e₂]
  exact h
theorem convex_measure_exists_lem_126 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (Q : MatrixLinearNs2836 T.src.a),
      (∀ v ≠ 0, T.d.convexMeasureDef_370 (Q.F v) = ((σ.push E).B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).F v) ∧
      (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (Q.F (e p 0)) ^ 2 ≤ zmodDef_400 (fun s => Q.F (absZmodDef_34 s)) ^ 2 ∧
      (∀ G, σ.ConvexMeasureNs460 G → Q.ConvexMeasureNs1696 (G.convexMeasureDef_358 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, IsZmodEventuallyPred p 1 v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨PolynomialRingsNs1658⟩⟩ := log_sum_ne_zero_lem matrixLinearDef_636 σ.S
  obtain ⟨T₁, E₁, u, hbq, hfix, hku, h_le_hyp_464, hpu⟩ := (σ.push PolynomialRingsNs1658.E).convex_measure_ne_zero_lem_202 (by simpa using hl)
  obtain ⟨T₂, E₂, Φ, good, hbl, h_step_hyp_49508⟩ := ((σ.push PolynomialRingsNs1658.E).push E₁).convex_measure_exists_lem_436 (by simpa using hl)
  have link : ConvexMeasureNs468.CoreArithmeticNs2200 (((σ.push PolynomialRingsNs1658.E).push E₁).push E₂) l Φ (E₂.i.convexMeasureDef_370 u) :=
    { val_fld_1826 := by simpa using hl
      matrixLinearDef_486 := hbl
      sumProdDef_16 := by
        refine (E₂.comm u).trans ?_
        rw [hbq]
        simp only [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.convex_measure_eq_lem_3480]
        exact convex_measure_eq_lem_1150 _ _ _ _
      fixed := fun g => by rw [← ConvexMeasureNs142.convex_measure_eq_lem_6662, hfix]
      abs_le_lem_984 := (convex_measure_prop_lem_716 _ _).2 hku }
  obtain ⟨T, E, Q, hF, h_lt_hyp_96, hK, hpos⟩ := link.convex_measure_exists_lem_126
  refine ⟨T, PolynomialRingsNs1658.E'.trans ((E₁.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)).trans ((E₂.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)).trans E)), Q,
    fun v core_arithmetic_eq_lem_15176 => ?_, h_lt_hyp_96, fun G hG => ?_, fun A hA => ?_⟩
  · rw [hF v core_arithmetic_eq_lem_15176]
    simp only [ConvexMeasureNs1978.convex_measure_eq_lem_3480]
    exact congrArg (fun x => E.i'.convexMeasureDef_370 (E₂.i'.convexMeasureDef_370 (E₁.i'.convexMeasureDef_370 x))) ((PolynomialRingsNs1658.convex_measure_ne_zero_lem_22 _).F core_arithmetic_eq_lem_15176).symm
  · have hG₁ := (hG.push PolynomialRingsNs1658.E).push E₁
    exact convex_measure_prop_lem_392 (hK _ ((convex_measure_iff_lem_234 E₂.i).2 hG₁.convex_measure_eq_lem_100) (h_step_hyp_49508 _ hG₁)
      ((convex_measure_prop_lem_716 _ _).2 (h_le_hyp_464 _ (hG.push PolynomialRingsNs1658.E))))
      ⟨congrArg (fun x => E.i.convexMeasureDef_370 (E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 x))) (PolynomialRingsNs1658.sum_eq_lem_4 G).1,
        congrArg (fun x => E.i.convexMeasureDef_370 (E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 x))) (PolynomialRingsNs1658.sum_eq_lem_4 G).2⟩
  · have hA₀ := PolynomialRingsNs1658.convex_measure_eq_lem_4796 σ.X 1 A hA
    have z₀ := (σ.X.convexMeasureDef_358 PolynomialRingsNs1658.E.i).matrix_linear_eq_zero_lem_1532 (.inr (convex_measure_eq_lem_5268 2)) hA₀ (v := e p 0)
      (ψ := IsZmodEventuallyPred p 0) (by simp) (convex_measure_eq_lem_5268 0) (by simp)
    have h₀ : tensorLiouvilleDef_126 (E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 (FilteredRingGrading.propIndicator (PolynomialRingsNs1658.E'.i.hom.app Unit A))))
        (l • E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 ((σ.X.convexMeasureDef_358 PolynomialRingsNs1658.E.i).H (IsZmodEventuallyPred p 0)))) = 0 := by
      rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_706, convex_measure_eq_lem_706, z₀.2, mul_zero]
    have hz : ∀ v ≠ 0, IsZmodEventuallyPred p 2 v = 0 → tensorLiouvilleDef_126 (E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 (FilteredRingGrading.propIndicator (PolynomialRingsNs1658.E'.i.hom.app Unit A))))
        (l • E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 ((σ.X.convexMeasureDef_358 PolynomialRingsNs1658.E.i).F v))) = 0 := fun v core_arithmetic_eq_lem_15176 h₂ => by
      rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_706, convex_measure_eq_lem_706, (ConvexMeasureNs468.convex_measure_eq_zero_lem_60 _ hA₀ core_arithmetic_eq_lem_15176 h₂).1, mul_zero]
    have h := hpos _ (hz _ (matrix_linear_ne_zero_lem 0) (by simp)) h₀ (ConvexMeasureNs468.convex_measure_le_lem_1892 Φ good h₀ hz zero_ne_one)
      (ConvexMeasureNs468.convex_measure_le_lem_1042 Φ good h₀ hz)
      (by rw [convex_measure_eq_lem_706]; simpa only [ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_5996] using hpu _ hA₀)
    simp only [ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_5996] at h
    exact h
theorem convex_measure_exists_lem_98 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T) (P : ConvexMeasureNs34 T.src.a),
      (σ.push E).ConvexMeasureNs74 P (ConvexMeasureNs884.const l).primePrimeDef_2 ∧
      ConvexMeasureNs2172 (l • σ.X.convexMeasureDef_358 E.i) P ∧ ∀ G, σ.ConvexMeasureNs460 G → ConvexMeasureNs92 (G.convexMeasureDef_358 E.i) P := by
  obtain ⟨T₁, E₁, Q', hF', -, hK', -⟩ := σ.det_sum_exists_lem.convex_measure_exists_lem_126 (by simpa using hl)
  obtain ⟨T₂, E₂, Q, hF, h_lt_hyp_96, hK, hpos⟩ := (σ.push E₁.convexMeasureDef_28).convex_measure_exists_lem_126 (by simpa using hl)
  obtain ⟨Q'', h_step_hyp_18628⟩ := ConvexMeasureNs468.convex_measure_eq_lem_2646 Q' E₂.i.convexMeasureDef_28
  have down : ∀ v ≠ 0, T₂.d.convexMeasureDef_370 (Q''.F v) =
      E₂.i'.convexMeasureDef_370 (E₁.i'.convexMeasureDef_370 ((σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).det_sum_exists_lem.F v)) := fun v core_arithmetic_eq_lem_15176 => by
    rw [h_step_hyp_18628]
    refine (E₂.comm _).trans (congrArg E₂.i'.convexMeasureDef_370 ((hF' v core_arithmetic_eq_lem_15176).trans ?_))
    simp only [ConvexMeasureNs1978.convex_measure_eq_lem_3480, ConvexMeasureNs1978.convex_measure_eq_lem_6312]
    rfl
  have up : T₂.d.convexMeasureDef_370 (Q.F (e p 0)) =
      E₂.i'.convexMeasureDef_370 (E₁.i'.convexMeasureDef_370 ((σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).F (e p 0))) := by
    rw [hF _ (matrix_linear_ne_zero_lem 0)]
    simp only [ConvexMeasureNs1978.convex_measure_eq_lem_3480]
    rfl
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (Q.F (e p 0)) (Q''.F (e p 0)) := by
    refine convex_measure_eq_lem_2786 T₂.d.toConvexMeasureNs2184 ?_
    show FilteredRingGrading.ConvexMeasureShiftNs (T₂.d.convexMeasureDef_370 _) (T₂.d.convexMeasureDef_370 _)
    rw [up, down _ (matrix_linear_ne_zero_lem 0)]
    have o := ConvexMeasureNs1874.core_arithmetic_eq_lem_16966 (σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2) 0
    rw [← convex_measure_eq_lem_1302] at o
    exact (convex_measure_eq_lem_2072 _ _).2 ((convex_measure_eq_lem_2072 E₁.i'.hom (E₁.i'.matrixLinearDef_900 Unit)).2 o)
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (Q.F (e p 0)) (Q''.F (e p 1)) = 0 := by
    refine le_antisymm ((convex_measure_le_lem_2206 T₂.d.toConvexMeasureNs2184 _ _).trans (le_of_eq ?_)) ?_
    · show tensorLiouvilleDef_126 (T₂.d.convexMeasureDef_370 _) (T₂.d.convexMeasureDef_370 _) = 0
      rw [up, down _ (matrix_linear_ne_zero_lem 1),
        show (σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).det_sum_exists_lem.F (e p 1) = _ from convex_measure_eq_lem_1302 _ 1, convex_measure_eq_lem_706, convex_measure_eq_lem_706]
      exact (σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).prop_fld_1788
    · rw [convex_measure_eq_lem_500]
      refine ConvexMeasureNs468.convex_measure_le_lem_382 Q.mean fun t => ?_
      have hk := convex_measure_prop_lem_856 σ.X E₁.i 0 (hK' _ σ.det_sum_exists_lem.convex_measure_eq_lem_5014).2
      rw [h_step_hyp_18628, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs826.convex_measure_eq_lem_6416]
      exact hpos _ fun v ψ core_arithmetic_eq_lem_15176 hψ h' =>
        ConvexMeasureNs468.convex_measure_prop_lem_1158 _ (fun g hg => ConvexMeasureNs468.convex_measure_eq_lem_4162 Q' g hg) hk core_arithmetic_eq_lem_15176 hψ h' t
  obtain ⟨P, h_step_hyp_56518, h_step_hyp_35220⟩ := convex_measure_eq_lem_3956 Q Q'' matrix_linear_eq_lem_3368 matrix_linear_eq_zero_lem_1342
  have h_step_hyp_40060 : ∀ i, P.h i = Q''.F (e p i) := fun i => by
    rw [ConvexMeasureNs34.h, h_step_hyp_35220 _ (convex_measure_eq_lem_5268 i), matrix_linear_eq_lem_8736]
  have compat : ∀ G, σ.ConvexMeasureNs460 G → ConvexMeasureNs92 (G.convexMeasureDef_358 (E₁.convexMeasureDef_28.trans E₂).i) P := fun G hG =>
    ((ConvexMeasureNs34.convex_measure_prop_lem_1810 (Q' := Q'') (fun i => h_step_hyp_56518 _) h_step_hyp_40060 (hK _ (hG.push E₁.convexMeasureDef_28))
      (convex_measure_prop_lem_392 (show Q''.ConvexMeasureNs1696 ((G.det_sum_exists_lem.convexMeasureDef_358 E₁.i).convexMeasureDef_358 E₂.i.convexMeasureDef_28) by
          obtain ⟨k₀, k₁⟩ := hK' _ hG.det_sum_exists_lem
          show _ ∧ _
          rw [h_step_hyp_18628, h_step_hyp_18628]
          exact ⟨(convex_measure_prop_lem_716 _ _).2 k₀, (convex_measure_prop_lem_716 _ _).2 k₁⟩)
        ⟨rfl, (convex_measure_eq_lem_6280 ((G.convexMeasureDef_358 E₁.convexMeasureDef_28.i).convexMeasureDef_358 E₂.i) 0).trans
          (congrArg (fun x => E₂.i.convexMeasureDef_370 (E₁.i.convexMeasureDef_370 x)) (convex_measure_eq_lem_6280 G 0)).symm⟩)).symm.congr
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  have X₀ := compat σ.X σ.convex_measure_eq_lem_5014
  have matrix_linear_le_lem_378 : T₂.d.CoreArithmeticNs3616 P ((σ.push (E₁.convexMeasureDef_28.trans E₂)).B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2) := by
    show _ ∧ _
    rw [ConvexMeasureNs1978.convex_measure_eq_lem_3480]
    refine ⟨?_, ?_⟩
    · exact ((congrArg T₂.d.convexMeasureDef_370 (h_step_hyp_56518 _)).trans up).symm
    · show _ = T₂.d.convexMeasureDef_370 (P.H (IsZmodEventuallyPred p 0))
      rw [h_step_hyp_35220 _ (convex_measure_eq_lem_5268 0), matrix_linear_eq_lem_8736, down _ (matrix_linear_ne_zero_lem 0)]
      exact congrArg (fun x => E₂.i'.convexMeasureDef_370 (E₁.i'.convexMeasureDef_370 x)) (convex_measure_eq_lem_1302 _ 0).symm
  exact ⟨T₂, _, P, ⟨X₀, matrix_linear_le_lem_378⟩, ConvexMeasureNs468.convex_measure_prop_lem_1262 ((σ.push _).convex_measure_eq_lem_6258 l) ⟨X₀, matrix_linear_le_lem_378⟩
    (by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using X₀.smul l 1) (ConvexMeasureNs34.convex_measure_eq_lem_3484 T₂.src.one (by
      show (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (P.F (e p 0)) ^ 2 ≤ zmodDef_400 (fun s => P.F (absZmodDef_34 s)) ^ 2
      simp only [h_step_hyp_56518]
      exact h_lt_hyp_96))
    ((σ.push _).B.convex_measure_eq_lem_4942 T₂.tgt.one _), compat⟩
omit [IsAlgClosed K] in
private theorem ConvexMeasureNs460.over {σ τ : ConvexMeasureNs860 K p} {E : Ext σ.S τ.S} (o : ConvexMeasureNs468.Over σ τ E) {G}
    (h : σ.ConvexMeasureNs460 G) : τ.ConvexMeasureNs460 (G.convexMeasureDef_358 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  refine ⟨γ, C, o.convex_measure_prop_lem_1812 hG, ?_⟩
  rw [o.X]
  exact convex_measure_eq_lem_7336 E.i C σ.X ▸ hC.convexMeasureDef_358 E.i
theorem convex_measure_exists_lem_362 :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext σ.S T), Nonempty (ConvexMeasureNs554 (σ.X.convexMeasureDef_358 E.i)) := by
  haveI := σ.B.fin
  obtain ⟨l, hd, hl⟩ := ConvexMeasureNs468.convex_measure_prop_lem_1828 (p := p) σ.B.m
  choose T E P hP using fun (τ : ConvexMeasureNs860 K p) n (h : IsPrimeAbsZmodEqZeroPred p τ.B.m (l n)) => τ.convex_measure_exists_lem_98 h
  let s : ℕ → {τ : ConvexMeasureNs860 K p // τ.B.m = σ.B.m} := fun n =>
    Nat.rec (motive := fun _ => {τ : ConvexMeasureNs860 K p // τ.B.m = σ.B.m}) ⟨σ, rfl⟩
      (fun k τ => ⟨τ.1.push (E τ.1 k (by rw [τ.2]; exact hl k)),
        (ConvexMeasureNs1978.convex_measure_eq_lem_5440 _ τ.1.S.tgt.one _).trans τ.2⟩) n
  have hs : ∀ n, IsPrimeAbsZmodEqZeroPred p (s n).1.B.m (l n) := fun n => by rw [(s n).2]; exact hl n
  obtain ⟨Ω, L, hL, mvpoly_poly_coeff_eq_lem_106⟩ := ConvexMeasureNs468.convex_measure_exists_lem_368 (fun n => (s n).1) (fun n => E _ n (hs n))
    fun n => ConvexMeasureNs468.convex_measure_eq_lem_6186 _ _
  let Q : ℕ → ConvexMeasureNs34 Ω.S.src.a := fun n => (P _ n (hs n)).convexMeasureDef_358 (L (n + 1)).i
  have key : ∀ m n, m + 1 ≤ n → ∃ Y : ConvexMeasureNs34 (s n).1.S.src.a, (s n).1.ConvexMeasureNs460 Y ∧
      Y.convexMeasureDef_358 (L n).i = Q m := fun m n h => by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨hH, hI, -⟩ := hP _ m (hs m)
      exact ⟨_, ⟨_, p * l m, hH,
        by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_70] using (hI.le (T _ _ _).src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨Y, hY, e⟩ := ih
      exact ⟨Y.convexMeasureDef_358 (E _ n (hs n)).i, ConvexMeasureNs460.over (ConvexMeasureNs468.convex_measure_eq_lem_6186 _ _) hY, (mvpoly_poly_coeff_eq_lem_106 n Y).trans e⟩
  have all : ∀ m n, ConvexMeasureNs92 (Q m) (Q n) := by
    suffices lt : ∀ m n, m + 1 ≤ n → ConvexMeasureNs92 (Q m) (Q n) from fun m n => by
      rcases lt_trichotomy m n with h | rfl | h
      exacts [lt m n h, matrix_linear_eq_lem_12230 _, (lt n m h).symm]
    intro m n h
    obtain ⟨Y, hY, e⟩ := key m n h
    have c := (convex_measure_iff_lem_234 (L (n + 1)).i).2 ((hP _ n (hs n)).2.2 _ hY)
    rwa [mvpoly_poly_coeff_eq_lem_106, e] at c
  have pick : ∀ t ∈ Set.range l, Ω.ConvexMeasureNs74 (Q (Function.invFun l t)) (ConvexMeasureNs884.const t).primePrimeDef_2 ∧
      ConvexMeasureNs2172 (t • Ω.X) (Q (Function.invFun l t)) := fun t ht => by
    have e := Function.invFun_eq ht
    generalize Function.invFun l t = k at e ⊢
    subst e
    have h := (hP _ k (hs k)).2.1.convex_measure_prop_lem_1110 (T _ _ _).src.one (convex_measure_eq_lem_382 (L (k + 1)).i _)
      (convex_measure_eq_lem_382 (L (k + 1)).i _)
    erw [convex_measure_eq_lem_7336, ← (hL (k + 1)).X] at h
    exact ⟨(hL _).convex_measure_prop_lem_1812 (hP _ k (hs k)).1, h⟩
  refine ⟨Ω.S, L 0, ?_⟩
  erw [← (hL 0).X]
  exact ⟨⟨Set.range l, hd, fun t => Q (Function.invFun l t), fun t ht => (pick t ht).2,
    fun t ht => (pick t ht).1.compat, fun _ _ _ _ => all _ _,
    fun t ht t' ht' h₀ h₁ h₂ => (ConvexMeasureNs468.convex_measure_prop_lem_1262 (pick t ht).1 (pick t' ht').1 (all _ _)
      (pick t' ht').2.injDef_56 (Ω.B.convex_measure_prop_lem_626 Ω.S.tgt.one h₀ h₁ h₂)).le Ω.S.src.one⟩⟩
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs370
