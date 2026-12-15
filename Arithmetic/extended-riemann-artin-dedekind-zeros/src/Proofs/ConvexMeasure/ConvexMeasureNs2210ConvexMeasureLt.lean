module

public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1350ConvexMeasureMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs2210
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.IsSaturated ArtinDedekindLSeries.ConvexMeasureNs1350

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private def IsConvexMeasureLtPred36 (m k : ℕ) (f : ℝ → ℕ) : AbsAbsStruct m :=
  fun i j μ => if j < f μ then μ.toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def injDef_140 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : AbsAbsStruct m :=
  fun i j μ => if j < f μ then (4 * (ϖ : ℝ) - μ).toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def mvpolyPolyDef_822 (m : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : AbsAbsStruct m :=
  fun i j μ => if j < f μ then ϖ * ((3 * (m - (i : ℕ)) : ℕ) : ℝ≥0) else 0

private theorem convex_measure_lt_lem_162 : (ϖ • zmodDef_272 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f) = mvpolyPolyDef_822 m ϖ f := by
  funext i j μ
  simp only [mvpolyPolyDef_822, zmodDef_272, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  unfold ArtinDedekindLSeries.IsSaturated.propIndicator
  by_cases h : j < f μ <;> simp [h]

private theorem convex_measure_eq_lem_1196 (hf : CoreArithmeticNs2290 p n ϖ f) : IsConvexMeasureEqPred56 n (IsConvexMeasureLtPred36 m k f) :=
  convex_measure_lt_of_measurable_lem_6 hf _ (fun _ => measurable_id.real_toNNReal.mul_const _) ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := convex_measure_mem_lem_204 hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
        push_cast; exact hμ.2
      · exact_mod_cast (by omega)

private theorem convex_measure_eq_lem_2008 (hf : CoreArithmeticNs2290 p n ϖ f) : IsConvexMeasureEqPred56 n (injDef_140 m k ϖ f) :=
  convex_measure_lt_of_measurable_lem_6 hf _ (fun _ => (measurable_const.sub measurable_id).real_toNNReal.mul_const _)
    ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := convex_measure_mem_lem_204 hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hμ.2])]
        push_cast; have := hμ.1; linarith [ϖ.2]
      · exact_mod_cast (by omega)

private theorem convex_measure_eq_lem_1574 (hf : CoreArithmeticNs2290 p n ϖ f) : IsConvexMeasureEqPred56 n (mvpolyPolyDef_822 m ϖ f) :=
  convex_measure_lt_of_measurable_lem_6 hf _ (fun _ => measurable_const) (ϖ * ((3 * m : ℕ) : ℝ≥0))
    fun i μ _ => by gcongr; exact_mod_cast (by omega)

private theorem convex_measure_eq_lem_1044 : ConvexMeasureNs1216 p (IsConvexMeasureLtPred36 m k f) := by
  intro i j μ _
  simp only [IsConvexMeasureLtPred36, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem convex_measure_le_lem_2192 : ConvexMeasureNs1216 p (injDef_140 m k ϖ f) := by
  intro i j μ _
  simp only [injDef_140, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem convex_measure_le_lem_3218 (i : Fin m) (l : ℕ) (μ : ℝ) :
    IsConvexMeasureLtPred36 m k f i.castSucc l μ ≤ IsConvexMeasureLtPred36 m k f i.succ l μ + μ.toNNReal := by
  simp only [IsConvexMeasureLtPred36, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · have e : m - (i : ℕ) + k = (m - ((i : ℕ) + 1) + k) + 1 := by omega
    rw [e, Nat.cast_succ, mul_add, mul_one]
  · simp

private theorem convex_measure_le_lem_2506 (hf : CoreArithmeticNs2290 p n ϖ f) (i : Fin m) (l : ℕ) (μ : ℝ) :
    mvpolyPolyDef_822 m ϖ f i.castSucc l μ ≤ mvpolyPolyDef_822 m ϖ f i.succ l μ + μ.toNNReal := by
  simp only [mvpolyPolyDef_822, Fin.val_succ, Fin.val_castSucc]
  split_ifs with h
  · have hμ := convex_measure_mem_lem_204 hf (by omega : 0 < f μ)
    have e : 3 * (m - (i : ℕ)) = 3 * (m - ((i : ℕ) + 1)) + 3 := by omega
    have h3 : 3 * ϖ ≤ μ.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
      push_cast; exact hμ.1
    rw [e, Nat.cast_add, mul_add]
    gcongr
    calc ϖ * ((3 : ℕ) : ℝ≥0) = 3 * ϖ := by push_cast; ring
      _ ≤ μ.toNNReal := h3
  · simp

open Classical in
private def mvpolyPolyMvpolyDef_70 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : AbsAbsStruct m :=
  if v = OnePoint.infty then IsConvexMeasureLtPred36 m k f else mvpolyPolyDef_822 m ϖ f

open Classical in
private def zmodZmodDef_164 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : AbsAbsStruct m :=
  if v = OnePoint.infty then injDef_140 m k ϖ f else 0

private def lift (p : ℕ) (v : OnePoint (ZMod p)) : Node2 :=
  Option.elim v none fun a => some (if a = -1 then -1 else if a = -2 then -2 else ((ZMod.val a : ℕ) : ℤ))

private theorem abs_zmod_ne_lem (v : OnePoint (ZMod p)) : (lift p v).IsSubmoduleIffPred p = v := by
  rcases v with _ | a
  · rfl
  · simp only [lift, Option.elim, Node2.IsSubmoduleIffPred]
    split_ifs with h1 h2
    · subst h1; push_cast; rfl
    · subst h2; push_cast; rfl
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl

private theorem zmod_ne_lem_14 : ((-1 : ℤ) : ZMod p) ≠ ((-2 : ℤ) : ZMod p) := by
  intro h
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (-2) p).1 h
  have h2 : (p : ℤ) ∣ 1 := by have := h1.neg_right; simpa using this
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  have := (Fact.out : p.Prime).one_lt
  omega

private theorem zmod_eq_zero_lem_44 : ConvexMeasureNs956 (0 : W.M.F) := ⟨∅, PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _⟩

private theorem convex_measure_eq_of_zmod_lem_80 {Z : towerBound → Fin (m + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : ℤ) :
    zmodZmodDef_46 S n (0 : AbsAbsStruct m) Z v = 0 := by
  unfold zmodZmodDef_46
  have h0 : (0 : AbsAbsStruct m) = (0 : ℝ≥0) • (0 : AbsAbsStruct m) := (_root_.zero_smul ℝ≥0 (0 : AbsAbsStruct m)).symm
  rw [h0, AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S (fun _ => core_arithmetic_eq_lem_22696 _) 0 (ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

private theorem convex_measure_eq_lem_7484 (hf : CoreArithmeticNs2290 p n ϖ f) :
    (ϖ • zmodDef_272 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) = IsConvexMeasureLtPred36 m k f + injDef_140 m k ϖ f := by
  funext i j μ
  simp only [zmodDef_272, Pi.smul_apply, Pi.add_apply, IsConvexMeasureLtPred36, injDef_140]
  simp only [ArtinDedekindLSeries.IsSaturated.propIndicator, smul_eq_mul, nsmul_eq_mul]
  by_cases h : j < f μ
  · simp only [h, if_true, mul_one]
    have hμ := convex_measure_mem_lem_204 hf (by omega : 0 < f μ)
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith),
      Real.coe_toNNReal _ (by linarith [hμ.2])]
    ring
  · simp [h]

private theorem zmod_ne_lem_58 : (-2 : ZMod p) ≠ -1 := fun h =>
  zmod_ne_lem_14 (by push_cast; exact h.symm)

private theorem convex_measure_mem_of_zmod_lem_20 (hf : CoreArithmeticNs2290 p n ϖ f) {Z : towerBound → Fin (m + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    ∀ v ∈ primeDef_168 p, (IsAbsZmodPropPred8 S n (mvpolyPolyMvpolyDef_70 m k ϖ f v) Z (lift p v) ⊞₂ IsAbsZmodPropPred8 S n (zmodZmodDef_164 m k ϖ f v) Z (lift p v) ⊞₂
      (0 : W.M.F)) = primeDef_210 S n (ϖ • zmodDef_272 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • zmodDef_272 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • zmodDef_272 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) Z v := by
  intro v core_arithmetic_eq_lem_15176
  rw [convex_measure_lt_lem_162]
  simp only [primeDef_168, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
  rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
  · have hne1 : Node2.IsSubmoduleIffPred p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_step_hyp_11876 : Node2.IsSubmoduleIffPred p (some (-1)) ≠ Node2.IsSubmoduleIffPred p none := hne1
    have hne2 : Node2.IsSubmoduleIffPred p (some (-1)) ≠ Node2.IsSubmoduleIffPred p (some (-2)) := fun h =>
      zmod_ne_lem_14 (Option.some_injective _ h)
    have hl : lift p (Node2.IsSubmoduleIffPred p (some (-1))) = some (-1) := by
      simp only [lift, Option.elim, Node2.IsSubmoduleIffPred]
      push_cast
      rw [if_pos rfl]
    rw [show mvpolyPolyMvpolyDef_70 m k ϖ f (Node2.IsSubmoduleIffPred p (some (-1))) = mvpolyPolyDef_822 m ϖ f from if_neg hne1,
      show zmodZmodDef_164 m k ϖ f (Node2.IsSubmoduleIffPred p (some (-1))) = 0 from if_neg hne1, hl]
    simp only [primeDef_210, if_neg h_step_hyp_11876, if_neg hne2, IsAbsZmodPropPred8, convex_measure_eq_of_zmod_lem_80 S IsConvexMeasureExistsPred82, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  · have hne1 : Node2.IsSubmoduleIffPred p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_step_hyp_11876 : Node2.IsSubmoduleIffPred p (some (-2)) ≠ Node2.IsSubmoduleIffPred p none := hne1
    have hl : lift p (Node2.IsSubmoduleIffPred p (some (-2))) = some (-2) := by
      simp only [lift, Option.elim, Node2.IsSubmoduleIffPred]
      push_cast
      rw [if_neg zmod_ne_lem_58, if_pos rfl]
    rw [show mvpolyPolyMvpolyDef_70 m k ϖ f (Node2.IsSubmoduleIffPred p (some (-2))) = mvpolyPolyDef_822 m ϖ f from if_neg hne1,
      show zmodZmodDef_164 m k ϖ f (Node2.IsSubmoduleIffPred p (some (-2))) = 0 from if_neg hne1, hl]
    simp only [primeDef_210, if_neg h_step_hyp_11876, IsAbsZmodPropPred8, convex_measure_eq_of_zmod_lem_80 S IsConvexMeasureExistsPred82, CoreArithmeticNs3666.convex_measure_eq_lem_2852, ite_true]
  · rw [show mvpolyPolyMvpolyDef_70 m k ϖ f (Node2.IsSubmoduleIffPred p none) = IsConvexMeasureLtPred36 m k f from if_pos rfl,
      show zmodZmodDef_164 m k ϖ f (Node2.IsSubmoduleIffPred p none) = injDef_140 m k ϖ f from if_pos rfl,
      show lift p (Node2.IsSubmoduleIffPred p none) = none from rfl]
    simp only [primeDef_210, IsAbsZmodPropPred8, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    rw [convex_measure_eq_lem_7484 hf]
    unfold zmodDef_228
    exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S (fun α => convex_measure_eq_lem_1196 hf _) (fun α => convex_measure_eq_lem_2008 hf _) IsConvexMeasureExistsPred82).symm

private theorem norm_sum_le_lem_2 (hf : CoreArithmeticNs2290 p n ϖ f) (artin_galois_eq_lem_782 : m + k = r) (μ : ℝ) :
    (∑ i, ∑ j ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (mvpolyPolyDef_822 m ϖ f i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (CoreArithmeticNs1482 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (mvpolyPolyDef_822 m ϖ f i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (CoreArithmeticNs1482 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsConvexMeasureLtPred36 m k f i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (CoreArithmeticNs1482 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n,
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((injDef_140 m k ϖ f ∘ Fin.rev) i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (CoreArithmeticNs1482 r m k f i j) μ : ℝ))
    - 2 * ∑ i, ArtinDedekindLSeries.ConvexMeasureNs188.rho m i * ∑ j ∈ Finset.range n,
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (CoreArithmeticNs1482 r m k f i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)
    - (ϖ : ℝ) * (∑ i, ∑ j ∈ Finset.range n,
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (CoreArithmeticNs1482 r m k f i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (CoreArithmeticNs1482 r m k f i j) μ : ℝ)) = 0 := by
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (sum_eq_zero_lem_196 m n (f μ) (hf.le μ) (fun ν => (ϖ : ℝ) * ((5 * r - k + (m - ν) : ℕ) : ℝ)))
    simp only [mvpolyPolyDef_822, IsConvexMeasureLtPred36, injDef_140, CoreArithmeticNs1482, Function.comp_apply, Fin.val_rev, ArtinDedekindLSeries.ConvexMeasureNs188.rho]
    by_cases h : (i : ℕ) + j < f μ
    · have hj : j < f μ := by omega
      have hI := convex_measure_mem_lem_204       hf (by omega : 0 < f μ)
      have hi : (i : ℕ) ≤ m := by omega
      have ht : m - ((i : ℕ) + j) ≤ m := Nat.sub_le _ _
      have h0 : 0 ≤ μ := by have := hI.1; have := ϖ.2; linarith
      have h4 : 0 ≤ 4 * (ϖ : ℝ) - μ := by linarith [hI.2]
      simp only [h, hj, if_true,
        show m - (m + 1 - ((i : ℕ) + 1)) + k = (i : ℕ) + k by omega,
        show 5 * r - k + (m - (i : ℕ) - j) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega,
        show 5 * r - k + (m - ((i : ℕ) + j)) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega]
      have hA : ((m - (i : ℕ) : ℕ) : ℝ) = (m : ℝ) - ((i : ℕ) : ℝ) := Nat.cast_sub hi
      have hB : ((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) = (m : ℝ) - ((m - ((i : ℕ) + j) : ℕ) : ℝ) :=
        Nat.cast_sub ht
      generalize m - ((i : ℕ) + j) = t at hB ⊢
      generalize m - (i : ℕ) = a at hA ⊢
      generalize m - t = b at hB ⊢
      push_cast
      rw [hA, hB, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h4]
      ring
    · simp [h]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

private theorem matrix_linear_prop_of_matrix_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hf : CoreArithmeticNs2290 p n ϖ f) (artin_galois_eq_lem_782 : m + k = r) :
    primeSumPrimeDef p n (mvpolyPolyDef_822 m ϖ f) (CoreArithmeticNs1482 r m k f) + primeSumPrimeDef p n (mvpolyPolyDef_822 m ϖ f) (CoreArithmeticNs1482 r m k f) +
      primeSumPrimeDef p n (IsConvexMeasureLtPred36 m k f) (CoreArithmeticNs1482 r m k f) + primePrimeDef_12 p n (injDef_140 m k ϖ f) (CoreArithmeticNs1482 r m k f) - sumPrimeDef_10 p n (CoreArithmeticNs1482 r m k f) =
      ϖ * primeSumPrimeDef p n (CoreArithmeticNs1482 r m k f) (CoreArithmeticNs1482 r m k f) := by
  have hP : IsConvexMeasureEqPred56 n (CoreArithmeticNs1482 r m k f) := convex_measure_eq_lem_3920 hf
  have h_step_hyp_32580 : IsConvexMeasureEqPred56 n (injDef_140 m k ϖ f ∘ Fin.rev) := fun i => convex_measure_eq_lem_2008 hf _
  rw [integrable_integral_eq_zero_lem_2, sum_integral_mem_lem_40 (convex_measure_eq_lem_1574 hf) hP, sum_integral_mem_lem_40 (convex_measure_eq_lem_1196 hf) hP, sum_integral_mem_lem_40 h_step_hyp_32580 hP,
    sum_integral_mem_lem_14 hW hP, sum_integral_mem_lem_40 hP hP]
  exact integral_eq_of_integrable_lem_2 (integrable_sum_mem_lem (convex_measure_eq_lem_1574 hf) hP) (integrable_sum_mem_lem (convex_measure_eq_lem_1196 hf) hP) (integrable_sum_mem_lem h_step_hyp_32580 hP)
    (integrable_sum_mem_lem_4 hW hP) (integrable_sum_mem_lem hP hP) _ (norm_sum_le_lem_2 hf artin_galois_eq_lem_782)

theorem convex_measure_le_of_zmod_lem_104 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : CoreArithmeticNs2290 p n ϖ f)
    (artin_galois_eq_lem_782 : m + k = r) {Z : towerBound → Fin (m + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    primeSumPrimeDef p n (CoreArithmeticNs1482 r m k f) (CoreArithmeticNs1482 r m k f) ≤ tensorLiouvilleDef_126 (core_arithmetic_eq_lem_134 S n ϖ m k f Z) (zmodZmodDef_46 S n (CoreArithmeticNs1482 r m k f) Z 0) := by
  classical
  have h_step_hyp_50318 : IsConvexMeasureEqPred56 n (CoreArithmeticNs1482 r m k f) := convex_measure_eq_lem_3920 hf
  have hy : ∀ v : OnePoint (ZMod p), IsConvexMeasureEqPred56 n (mvpolyPolyMvpolyDef_70 m k ϖ f v) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = OnePoint.infty
    · rw [mvpolyPolyMvpolyDef_70, if_pos core_arithmetic_eq_lem_15176]; exact convex_measure_eq_lem_1196 hf
    · rw [mvpolyPolyMvpolyDef_70, if_neg core_arithmetic_eq_lem_15176]; exact convex_measure_eq_lem_1574 hf
  have hy₀ : ∀ v : OnePoint (ZMod p), IsConvexMeasureEqPred56 n (zmodZmodDef_164 m k ϖ f v) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = OnePoint.infty
    · rw [zmodZmodDef_164, if_pos core_arithmetic_eq_lem_15176]; exact convex_measure_eq_lem_2008 hf
    · rw [zmodZmodDef_164, if_neg core_arithmetic_eq_lem_15176]; exact core_arithmetic_eq_lem_22696
  have h_step_hyp_33060 : ∀ v : OnePoint (ZMod p), ConvexMeasureNs1216 p (zmodZmodDef_164 m k ϖ f v) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = OnePoint.infty
    · rw [zmodZmodDef_164, if_pos core_arithmetic_eq_lem_15176]; exact convex_measure_le_lem_2192
    · rw [zmodZmodDef_164, if_neg core_arithmetic_eq_lem_15176]; exact fun _ _ _ _ => le_rfl
  have val_fld_2332 : ∀ (v : OnePoint (ZMod p)) (i : Fin m) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', CoreArithmeticNs1482 r m k f i' l' μ ≠ 0) →
      mvpolyPolyMvpolyDef_70 m k ϖ f v i.castSucc l μ ≤ mvpolyPolyMvpolyDef_70 m k ϖ f v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    by_cases core_arithmetic_eq_lem_15176 : v = OnePoint.infty
    · rw [mvpolyPolyMvpolyDef_70, if_pos core_arithmetic_eq_lem_15176]; exact convex_measure_le_lem_3218 i l μ
    · rw [mvpolyPolyMvpolyDef_70, if_neg core_arithmetic_eq_lem_15176]; exact convex_measure_le_lem_2506 hf i l μ
  have h_step_hyp_41434 : ∀ v : OnePoint (ZMod p), lift p v = none → ConvexMeasureNs1216 p (mvpolyPolyMvpolyDef_70 m k ϖ f v) := fun v core_arithmetic_eq_lem_15176 => by
    have : v = OnePoint.infty := by rw [← abs_zmod_ne_lem v, core_arithmetic_eq_lem_15176]; rfl
    subst this
    rw [mvpolyPolyMvpolyDef_70, if_pos rfl]
    exact convex_measure_eq_lem_1044
  have key := convex_measure_prop_of_zmod_lem_280 S hW hn IsConvexMeasureExistsPred82 h_step_hyp_50318 convex_measure_eq_lem_4158 (primeDef_168 p) (mvpolyPolyMvpolyDef_70 m k ϖ f) (zmodZmodDef_164 m k ϖ f) hy hy₀
    h_step_hyp_33060 val_fld_2332 (lift p) (lift p) abs_zmod_ne_lem abs_zmod_ne_lem h_step_hyp_41434 (fun _ => (0 : W.M.F)) (fun _ => zmod_eq_zero_lem_44) (some 0)
  have val_fld_5684 := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_7684 (C := primeDef_168 p) (convex_measure_mem_of_zmod_lem_20 S (k := k) hf IsConvexMeasureExistsPred82) (Node2.IsSubmoduleIffPred p (some 0))
  have hsum : ∑ v ∈ primeDef_168 p, (primeSumPrimeDef p n (mvpolyPolyMvpolyDef_70 m k ϖ f v) (CoreArithmeticNs1482 r m k f) + primePrimeDef_12 p n (zmodZmodDef_164 m k ϖ f v) (CoreArithmeticNs1482 r m k f))
      - sumPrimeDef_10 p n (CoreArithmeticNs1482 r m k f) = ϖ * primeSumPrimeDef p n (CoreArithmeticNs1482 r m k f) (CoreArithmeticNs1482 r m k f) := by
    have hne1 : Node2.IsSubmoduleIffPred p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hne2 : Node2.IsSubmoduleIffPred p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_ne_hyp_434 : Node2.IsSubmoduleIffPred p (some (-1)) ≠ Node2.IsSubmoduleIffPred p (some (-2)) := fun h =>
      zmod_ne_lem_14 (Option.some_injective _ h)
    have hN : primeDef_168 p = {Node2.IsSubmoduleIffPred p (some (-1)), Node2.IsSubmoduleIffPred p (some (-2)), Node2.IsSubmoduleIffPred p none} := by
      ext x; simp [primeDef_168]
    have h1 : Node2.IsSubmoduleIffPred p (some (-1)) ∉ ({Node2.IsSubmoduleIffPred p (some (-2)), Node2.IsSubmoduleIffPred p none} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h_ne_hyp_434, hne1⟩
    have h2 : Node2.IsSubmoduleIffPred p (some (-2)) ∉ ({Node2.IsSubmoduleIffPred p none} : Finset (OnePoint (ZMod p))) := by
      simp only [Finset.mem_singleton]
      exact hne2
    rw [hN, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      show mvpolyPolyMvpolyDef_70 m k ϖ f (Node2.IsSubmoduleIffPred p (some (-1))) = mvpolyPolyDef_822 m ϖ f from if_neg hne1,
      show zmodZmodDef_164 m k ϖ f (Node2.IsSubmoduleIffPred p (some (-1))) = 0 from if_neg hne1,
      show mvpolyPolyMvpolyDef_70 m k ϖ f (Node2.IsSubmoduleIffPred p (some (-2))) = mvpolyPolyDef_822 m ϖ f from if_neg hne2,
      show zmodZmodDef_164 m k ϖ f (Node2.IsSubmoduleIffPred p (some (-2))) = 0 from if_neg hne2,
      show mvpolyPolyMvpolyDef_70 m k ϖ f (Node2.IsSubmoduleIffPred p none) = IsConvexMeasureLtPred36 m k f from if_pos rfl,
      show zmodZmodDef_164 m k ϖ f (Node2.IsSubmoduleIffPred p none) = injDef_140 m k ϖ f from if_pos rfl, core_arithmetic_eq_zero_of_prime_lem_8]
    have := matrix_linear_prop_of_matrix_lem hW hf artin_galois_eq_lem_782
    linarith
  rw [hsum] at key
  have h_irred_hyp : (0 : ℝ) < (ϖ : ℝ) := by exact_mod_cast hϖ
  unfold core_arithmetic_eq_lem_134
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_1146, ← val_fld_5684, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ h_irred_hyp]
  calc primeSumPrimeDef p n (CoreArithmeticNs1482 r m k f) (CoreArithmeticNs1482 r m k f) * ϖ = ϖ * primeSumPrimeDef p n (CoreArithmeticNs1482 r m k f) (CoreArithmeticNs1482 r m k f) := mul_comm _ _
    _ ≤ _ := key

end ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs2210
