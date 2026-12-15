module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs2132ArtinGaloisLe
import Proofs.ConvexMeasure.ConvexMeasureNs1702MeasurablePrimeLe
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs144
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def zmodDef_150 (U : Set ℝ) (a : AbsAbsStruct r) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → Node2) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z (ℓ v) else IsAbsZmodPropPred8 S n a Z (ℓ v)

private theorem convex_measure_eq_lem_804 : IsConvexMeasureEqPred56 n (0 : AbsAbsStruct r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem convex_measure_eq_zero_lem_648 : ConvexMeasureNs956 (0 : W.M.F) := ⟨∅, PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _⟩

private theorem convex_measure_eq_zero_lem_954 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) : IsAbsZmodPropPred8 S n (0 : AbsAbsStruct r) Z v = 0 := by
  have h0 : (0 : AbsAbsStruct r) = (0 : ℝ≥0) • (0 : AbsAbsStruct r) := (_root_.zero_smul ℝ≥0 (0 : AbsAbsStruct r)).symm
  rw [h0, convex_measure_eq_lem_6202 S convex_measure_eq_lem_804 0 IsConvexMeasureExistsPred82 v, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

private theorem convex_measure_eq_zero_lem_600 (b : AbsAbsStruct r) : primePrimeDef_12 p n (0 : AbsAbsStruct r) b = 0 := by
  simp [primePrimeDef_12, primeSumPrimeDef, AnalyticZeroFree.Cone.matrixMatrixDef_4, AnalyticZeroFree.core_arithmetic_prop_lem_2, primeIntegralPrimeDef]

private theorem sum_eq_zero_lem_254 {f : ℕ → ℝ → ℝ≥0} (hf : AnalyticZeroFree.ConvexMeasureNs1910 n f) (k : ℕ) : AnalyticZeroFree.ConvexMeasureNs1910 n (k • f) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0 k f]
  exact AnalyticZeroFree.ConvexMeasureNs1702.combinatorics_graph_eq_lem_3096 hf _

private theorem convex_measure_eq_lem_7354 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) {f : ℕ → ℝ → ℝ≥0} (hfU : ∀ j, ∀ μ ∉ U, f j μ = 0)
    (c : ℕ) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (c • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) f =
      c * ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal) := by
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hjn, ↓reduceIte, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator, artinGaloisDef_1432]
  by_cases hμU : μ ∈ U
  · have h_step_hyp_37714 : μ ∈ matrix_linear_eq_lem_80 p := hUI hμU
    simp only [hμU, h_step_hyp_37714, ↓reduceIte, nsmul_eq_mul]
    push_cast
    ring
  · simp only [hμU, ↓reduceIte, hfU j μ hμU, _root_.smul_zero]
    split_ifs <;> simp

open Classical in
theorem convex_measure_prop_of_zmod_lem_216 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0} (h_step_hyp_13304 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a)
    (haI : IsConvexMeasureLePred148 p a) (h_le_hyp_8424 : IsPrimeLePred16 p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) (s : OnePoint (ZMod p)) :
    (K.card : ℝ) * norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n a Z (ℓ s)) ^ 2 + tensorLiouvilleDef_126 (zmodZmodDef_46 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z 0) (IsAbsZmodPropPred8 S n a Z (ℓ s)) ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (insert v₁ (insert v₂ K)) (zmodDef_150 S U a Z v₁ v₂ ℓ) s) (IsAbsZmodPropPred8 S n a Z (ℓ s)) := by
  classical
  have h_step_hyp_16730 : MeasurableSet U := hUo.measurableSet
  have hB : AnalyticZeroFree.ConvexMeasureNs1910 n (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) :=
    AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 hW h_step_hyp_16730 hUI le_rfl
  have hUT : IsConvexMeasureEqPred56 n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) := fun _ => sum_eq_zero_lem_254 hB _
  have h_mem_hyp_3372 : IsConvexMeasureEqPred56 n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) := fun _ => sum_eq_zero_lem_254 hB _
  have h_step_hyp_25936 : ConvexMeasureNs1216 p (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) := by
    intro i j μ _
    simp only [convexMeasureDef_56, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
    exact nsmul_le_nsmul_left (by positivity) (by omega)
  let y : OnePoint (ZMod p) → AbsAbsStruct r := fun v => if v = v₁ ∨ v = v₂ then convexMeasureDef_56 r n (artinGaloisDef_1432 U) else a
  have hy : ∀ v, IsConvexMeasureEqPred56 n (y v) := fun v => by
    dsimp only [y]; split_ifs
    · exact hUT
    · exact ha
  have val_fld_2332 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', a i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ coeff_ne_zero_of_val_lem
    dsimp only [y]
    split_ifs
    · have hμU : μ ∈ U := by
        by_contra h
        obtain ⟨i', l', h'⟩ := coeff_ne_zero_of_val_lem
        exact h' (haU i' l' μ h)
      simp only [convexMeasureDef_56, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
      have hb : AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U) l μ ≤ μ.toNNReal := by
        unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
        split_ifs
        · simp [artinGaloisDef_1432, hμU]
        · simp
      have hi := i.isLt
      have hr : r - (i : ℕ) = (r - ((i : ℕ) + 1)) + 1 := by omega
      rw [hr, succ_nsmul]
      exact add_le_add le_rfl hb
    · exact h_le_hyp_8424 i l μ hμ
  have h_step_hyp_41434 : ∀ v, ℓ v = none → ConvexMeasureNs1216 p (y v) := fun v _ => by
    dsimp only [y]; split_ifs
    · exact h_step_hyp_25936
    · exact haI.1
  have key := convex_measure_prop_of_zmod_lem_280 S hW hn IsConvexMeasureExistsPred82 ha haI (insert v₁ (insert v₂ K)) y (fun _ => (0 : AbsAbsStruct r)) hy
    (fun _ => convex_measure_eq_lem_804) (fun _ _ _ _ _ => le_rfl) val_fld_2332 ℓ ℓ hℓ hℓ h_step_hyp_41434 (fun _ => (0 : W.M.F))
    (fun _ => convex_measure_eq_zero_lem_648) (ℓ s)
  have h_step_hyp_26934 : zmodDef_6 p (insert v₁ (insert v₂ K))
      (fun v => IsAbsZmodPropPred8 S n (y v) Z (ℓ v) ⊞₂ IsAbsZmodPropPred8 S n (0 : AbsAbsStruct r) Z (ℓ v) ⊞₂ (0 : W.M.F)) ((ℓ s).IsSubmoduleIffPred p) =
      zmodDef_6 p (insert v₁ (insert v₂ K)) (zmodDef_150 S U a Z v₁ v₂ ℓ) s := by
    rw [hℓ s]
    congr 1
    funext v
    simp only [convex_measure_eq_zero_lem_954 S IsConvexMeasureExistsPred82, CoreArithmeticNs3666.convex_measure_eq_lem_2852, zmodDef_150, y]
    split_ifs <;> rfl
  refine le_trans ?_ (key.trans_eq (congrArg (fun x => tensorLiouvilleDef_126 x (IsAbsZmodPropPred8 S n a Z (ℓ s))) h_step_hyp_26934))
  set A := IsAbsZmodPropPred8 S n a Z (ℓ s) with h_step_hyp_60346
  have hA : norm_integral_eq_of_measurable_lem A ^ 2 = primeSumPrimeDef p n a a := by
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]; exact convex_measure_eq_lem_1360 S ha ha IsConvexMeasureExistsPred82 (ℓ s)
  have hV : tensorLiouvilleDef_126 (zmodZmodDef_46 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z 0) A = primeSumPrimeDef p n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) a := by
    have e : zmodZmodDef_46 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z 0 = IsAbsZmodPropPred8 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z (ℓ s) := by
      rw [convex_measure_eq_lem_7518 S h_mem_hyp_3372 (fun _ => rfl) IsConvexMeasureExistsPred82 (ℓ s)]
      exact convex_measure_eq_lem_7518 S h_mem_hyp_3372 (fun _ => rfl) IsConvexMeasureExistsPred82 (some 0)
    rw [e]; exact convex_measure_eq_lem_1360 S h_mem_hyp_3372 ha IsConvexMeasureExistsPred82 (ℓ s)
  let Dg : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal)
  have hUg : primeSumPrimeDef p n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) a = ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => convex_measure_eq_lem_7354 hUI (fun j μ hμ => haU i j μ hμ) _
  have h_step_hyp_8528 : primeSumPrimeDef p n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) a = ∑ i : Fin (r + 1), (r : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => convex_measure_eq_lem_7354 hUI (fun j μ hμ => haU i j μ hμ) _
  have matrix_linear_eq_lem_5466 : sumPrimeDef_10 p n a = 2 * ∑ i, rho r i * Dg i := rfl
  have h_step_hyp_57016 : 2 * ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i - 2 * ∑ i, rho r i * Dg i =
      ∑ i : Fin (r + 1), (r : ℝ) * Dg i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    unfold rho
    ring
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hy1 : y v₁ = convexMeasureDef_56 r n (artinGaloisDef_1432 U) := ite_eq_left (Or.inl rfl)
  have hy2 : y v₂ = convexMeasureDef_56 r n (artinGaloisDef_1432 U) := ite_eq_left (Or.inr rfl)
  have h_step_hyp_17542 : ∀ v ∈ K, primeSumPrimeDef p n (y v) a + primePrimeDef_12 p n (0 : AbsAbsStruct r) a = primeSumPrimeDef p n a a := fun v core_arithmetic_eq_lem_15176 => by
    have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ core_arithmetic_eq_lem_15176)
    have matrix_linear_eq_lem_4296 : v ≠ v₂ := fun e => h₂ (e ▸ core_arithmetic_eq_lem_15176)
    have hya : y v = a := ite_eq_right (by rintro (h | h) <;> contradiction)
    rw [hya, convex_measure_eq_zero_lem_600, add_zero]
  show (K.card : ℝ) * norm_integral_eq_of_measurable_lem A ^ 2 + tensorLiouvilleDef_126 (zmodZmodDef_46 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z 0) A ≤
    ∑ v ∈ insert v₁ (insert v₂ K), (primeSumPrimeDef p n (y v) a + primePrimeDef_12 p n (0 : AbsAbsStruct r) a) - sumPrimeDef_10 p n a
  rw [Finset.sum_insert hm₁, Finset.sum_insert h₂, Finset.sum_congr rfl h_step_hyp_17542, Finset.sum_const,
    nsmul_eq_mul, hy1, hy2, convex_measure_eq_zero_lem_600, add_zero, hA, hV, h_step_hyp_8528, hUg, matrix_linear_eq_lem_5466]
  linarith [h_step_hyp_57016]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs144
