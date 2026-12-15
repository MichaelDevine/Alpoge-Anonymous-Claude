module

public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

variable {r m k : ℕ}

theorem convex_measure_prop_lem_896 {R : Type*} [CommRing R] (artin_galois_eq_lem_782 : m + k = r) (Z : Fin (r + 1) → R) (s : R) (i : Fin (m + 1)) :
    (((k + (i : ℕ)).choose k : ℕ) : R) * sumDef_528 s Z ⟨k + (i : ℕ), by have := i.isLt; omega⟩ =
      sumDef_528 s (core_arithmetic_prop_lem_12 r k m Z) i := by
  subst artin_galois_eq_lem_782
  classical
  set IsAbsExistsPred236 : ℕ → R := fun l => if h : l < m + k + 1 then Z ⟨l, h⟩ else 0 with h_le_hyp_1566
  have artin_galois_eq_lem_6348 : ∀ (j : ℕ) (hj : j < m + k + 1), sumDef_528 s Z ⟨j, hj⟩ =
      ∑ l ∈ Finset.range (m + k + 1), ((l.choose j : ℕ) : R) * s ^ (l - j) * IsAbsExistsPred236 l := by
    intro j hj
    simp only [sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [h_le_hyp_1566, dif_pos l.isLt, Fin.eta]
  have core_arithmetic_eq_of_matrix_lem_356 : sumDef_528 s (core_arithmetic_prop_lem_12 (m + k) k m Z) i =
      ∑ x ∈ Finset.range (m + 1), ((x.choose (i : ℕ) : ℕ) : R) * s ^ (x - i) *
        ((((x + k).choose k : ℕ) : R) * IsAbsExistsPred236 (x + k)) := by
    simp only [sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (l : ℕ) + k ≤ m + k := by omega
    have h2 : (l : ℕ) + k < m + k + 1 := by omega
    simp only [core_arithmetic_prop_lem_12, h_le_hyp_1566, dif_pos h1, dif_pos h2]
  have hc : ∀ x : ℕ, (k + (i : ℕ)).choose k * (k + x).choose (k + (i : ℕ)) = x.choose i * (k + x).choose k := by
    intro x
    by_cases hix : (i : ℕ) ≤ x
    · have h := Nat.choose_mul (n := k + x) (k := k + (i : ℕ)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      rw [mul_comm, h, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k + x < k + (i : ℕ)), Nat.choose_eq_zero_of_lt (by omega : x < (i : ℕ))]
      simp
  rw [artin_galois_eq_lem_6348 (k + (i : ℕ)) (by omega), core_arithmetic_eq_of_matrix_lem_356, show m + k + 1 = k + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero (fun l hl => by
      rw [Finset.mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l < k + (i : ℕ))]
      simp), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_sub_add_left, show x + k = k + x from add_comm x k]
  have hcR : (((k + (i : ℕ)).choose k : ℕ) : R) * (((k + x).choose (k + (i : ℕ)) : ℕ) : R) =
      ((x.choose (i : ℕ) : ℕ) : R) * (((k + x).choose k : ℕ) : R) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hc x]
  linear_combination (s ^ (x - (i : ℕ)) * IsAbsExistsPred236 (k + x)) * hcR

theorem convex_measure_eq_of_zmod_lem_634 (hpr : r < p) (artin_galois_eq_lem_782 : m + k = r) {a : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a)
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : ℤ) :
    zmodZmodDef_46 S n (core_arithmetic_eq_lem_18000 r k a) Z v = zmodZmodDef_46 S n a (fun ω => core_arithmetic_prop_lem_12 r k m (Z ω)) v := by
  subst artin_galois_eq_lem_782
  classical
  have h_mem_hyp_2596 : MatrixLinearNs1134 fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω) := ConvexMeasureNs188.MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω) α) h_mem_hyp_2596
  let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
    ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
  have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ α : Fin (m + k + 1), (α : ℕ) < k → core_arithmetic_eq_lem_18000 (m + k) k a α = 0 := by
    intro α hα
    funext j μ
    simp only [core_arithmetic_eq_lem_18000]
    rw [dif_neg (fun h => absurd h.1 (by omega))]
    rfl
  have h_step_hyp_34514 : ∀ α : Fin (m + k + 1), (hα : k ≤ (α : ℕ)) →
      core_arithmetic_eq_lem_18000 (m + k) k a α = a ⟨(α : ℕ) - k, by omega⟩ := by
    intro α hα
    funext j μ
    simp only [core_arithmetic_eq_lem_18000]
    rw [dif_pos ⟨hα, by omega⟩]
  have hu : ∀ α, AnalyticZeroFree.primeZmodDef_20 S n (core_arithmetic_eq_lem_18000 (m + k) k a α) (fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω) α) ∈ ℒ := by
    intro α
    by_cases hα : k ≤ (α : ℕ)
    · rw [h_step_hyp_34514 α hα]; exact hmem α _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (ha _))
    · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 α (by omega), AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S (ConvexMeasureNs188.MatrixLinearNs532.convex_measure_eq_lem_5760 h_mem_hyp_2596 α)]; exact h_step_hyp_57356.zero
  simp only [zmodZmodDef_46, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
  rw [h_step_hyp_57356.core_arithmetic_eq_lem_23568 i hu ?_]
  · refine convex_measure_eq_lem_5068 fun l _ => ?_
    have matrix_linear_eq_lem_8968 : core_arithmetic_eq_lem_18000 (m + k) k a (i l) = a l := by
      rw [h_step_hyp_34514 (i l) (by rw [hi]; omega)]
      exact congrArg a (Fin.ext (by simp only [hi]; omega))
    have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
      intro hd
      have h1 : p ∣ (k + (l : ℕ)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := ((Fact.out : p.Prime).dvd_factorial).1 h1
      have := l.isLt
      omega
    have primeSpectrumIdealPrimeDef : (fun ω => sumDef_528 (v : ZMod (p ^ n)) (core_arithmetic_prop_lem_12 (m + k) k m (Z ω)) l) =
        fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * sumDef_528 (v : ZMod (p ^ n)) (Z ω) (i l) := by
      funext ω
      rw [ZMod.coe_unitOfCoprime, ← convex_measure_prop_lem_896 rfl (Z ω) _ l]
      rfl
    simp only [Function.comp_apply]
    rw [matrix_linear_eq_lem_8968, primeSpectrumIdealPrimeDef, AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_574 S (ha l) _ (ConvexMeasureNs188.MatrixLinearNs532.convex_measure_eq_lem_5760 h_mem_hyp_2596 (i l))]
  · intro α hα
    have := α.isLt
    have hlt : (α : ℕ) < k := by
      by_contra IsSumExistsPred28
      exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
    show AnalyticZeroFree.primeZmodDef_20 S n (core_arithmetic_eq_lem_18000 (m + k) k a α) (fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω) α) = 0
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152 α hlt]
    exact AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S (ConvexMeasureNs188.MatrixLinearNs532.convex_measure_eq_lem_5760 h_mem_hyp_2596 α)

private theorem convex_measure_prop_lem_294 {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : CoreArithmeticNs2290 p n ϖ f) (c : ℕ) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (ϖ • (c • propIndicator f)) := by
  refine ⟨fun j => ?_, ⟨ϖ * c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · show Measurable fun μ => ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    exact (measurable_from_nat (f := fun q => ϖ • (c • (if j < q then (1 : ℝ≥0) else 0)))).comp hf.measurable
  · show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ * c
    split_ifs <;> simp
  · show ϖ • (c • (if j + 1 < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega : j < f μ) h2
    · simp
    · exact le_rfl
  · funext μ
    show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) = 0
    rw [if_neg (by have := hf.le μ; omega), _root_.smul_zero, _root_.smul_zero]

theorem convex_measure_eq_of_zmod_lem_196 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} {f : ℝ → ℕ}
    (hf : CoreArithmeticNs2290 p n ϖ f) (artin_galois_eq_lem_782 : m + k = r) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    core_arithmetic_eq_lem_134 S n ϖ m k f (fun ω => core_arithmetic_prop_lem_12 r k m (Z ω)) =
      ϖ⁻¹ • zmodDef_6 p (primeDef_168 p)
        (primeDef_210 S n (core_arithmetic_eq_lem_18000 r k (ϖ • zmodDef_272 (m := m) (fun i => 3 * (m - i)) f))
          (core_arithmetic_eq_lem_18000 r k (ϖ • zmodDef_272 (m := m) (fun i => 3 * (m - i)) f))
          (ϖ • zmodDef_272 (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) f) Z) (Node2.IsSubmoduleIffPred p (some 0)) := by
  subst artin_galois_eq_lem_782
  classical
  have hrows : IsConvexMeasureEqPred56 n (ϖ • zmodDef_272 (m := m) (fun i => 3 * (m - i)) f) := fun i => convex_measure_prop_lem_294 hf _
  have hinf : zmodDef_228 S n (ϖ • zmodDef_272 (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => core_arithmetic_prop_lem_12 (m + k) k m (Z ω)) =
      zmodDef_228 S n (ϖ • zmodDef_272 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α ω => Z ω α) IsConvexMeasureExistsPred82
    let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
      ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
    have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
    have hu : ∀ α, AnalyticZeroFree.primeZmodDef_20 S n ((ϖ • zmodDef_272 (m := m + k)
        (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) (Fin.rev α)) (fun ω => Z ω α) ∈ ℒ :=
      fun α => hmem α _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (convex_measure_prop_lem_294 hf _))
    simp only [zmodDef_228, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, Function.comp_apply]
    rw [h_step_hyp_57356.core_arithmetic_eq_lem_23568 i hu ?_]
    · refine convex_measure_eq_lem_5068 fun l _ => ?_
      simp only [Function.comp_apply]
      have hl := l.isLt
      have h_step_hyp_32032 : ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) = m - l := by rw [Fin.val_rev, hi]; omega
      have h_eq_hyp_146 : ((Fin.rev l : Fin (m + 1)) : ℕ) = m - l := by rw [Fin.val_rev]; omega
      have artin_galois_le_lem_3434 : (ϖ • zmodDef_272 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev (i l)) = (ϖ • zmodDef_272 (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l) := by
        show ϖ • ((if ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev (i l) : ℕ)) else 0) •
          propIndicator f) = ϖ • ((4 * (m - (Fin.rev l : ℕ) + k)) • propIndicator f)
        have e : 4 * (m + k - (m - (l : ℕ))) = 4 * (m - (m - (l : ℕ)) + k) := by omega
        rw [h_step_hyp_32032, h_eq_hyp_146, if_pos (Nat.sub_le m l), e]
      have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
        intro hd
        have h1 : p ∣ (k + (l : ℕ)).factorial := by
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
        have := ((Fact.out : p.Prime).dvd_factorial).1 h1
        omega
      have primeSpectrumIdealPrimeDef : (fun ω => core_arithmetic_prop_lem_12 (m + k) k m (Z ω) l) =
          fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * Z ω (i l) := by
        funext ω
        rw [ZMod.coe_unitOfCoprime]
        simp only [core_arithmetic_prop_lem_12]
        rw [dif_pos (by omega)]
        exact congrArg₂ (· * ·) (by rw [Nat.add_comm (l : ℕ) k])
          (congrArg (Z ω) (Fin.ext (by rw [hi]; show (l : ℕ) + k = k + l; omega)))
      rw [artin_galois_le_lem_3434, primeSpectrumIdealPrimeDef]
      exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_574 S (convex_measure_prop_lem_294 hf _ :
        AnalyticZeroFree.ConvexMeasureNs1910 n ((ϖ • zmodDef_272 (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l))) _
        (ConvexMeasureNs188.MatrixLinearNs532.convex_measure_eq_lem_5760 IsConvexMeasureExistsPred82 (i l))
    · intro α hα
      have := α.isLt
      have hlt : (α : ℕ) < k := by
        by_contra IsSumExistsPred28
        exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
      have hz : (ϖ • zmodDef_272 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev α) = 0 := by
        show ϖ • ((if ((Fin.rev α : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev α : ℕ)) else 0) •
          propIndicator f) = 0
        rw [if_neg (by rw [Fin.val_rev]; omega), zero_smul, _root_.smul_zero]
      show AnalyticZeroFree.primeZmodDef_20 S n _ (fun ω => Z ω α) = 0
      rw [hz]
      exact AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S (ConvexMeasureNs188.MatrixLinearNs532.convex_measure_eq_lem_5760 IsConvexMeasureExistsPred82 α)
  have val_fld_5684 : primeDef_210 S n (ϖ • zmodDef_272 (m := m) (fun i => 3 * (m - i)) f) (ϖ • zmodDef_272 (m := m) (fun i => 3 * (m - i)) f)
      (ϖ • zmodDef_272 (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => core_arithmetic_prop_lem_12 (m + k) k m (Z ω)) =
      primeDef_210 S n (core_arithmetic_eq_lem_18000 (m + k) k (ϖ • zmodDef_272 (m := m) (fun i => 3 * (m - i)) f))
        (core_arithmetic_eq_lem_18000 (m + k) k (ϖ • zmodDef_272 (m := m) (fun i => 3 * (m - i)) f))
        (ϖ • zmodDef_272 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    funext w
    unfold primeDef_210
    split_ifs
    · exact hinf
    · exact (convex_measure_eq_of_zmod_lem_634 S hpr rfl hrows IsConvexMeasureExistsPred82 (-2)).symm
    · exact (convex_measure_eq_of_zmod_lem_634 S hpr rfl hrows IsConvexMeasureExistsPred82 (-1)).symm
  unfold core_arithmetic_eq_lem_134
  rw [val_fld_5684]

end ArtinDedekindLSeries.IsSaturated
