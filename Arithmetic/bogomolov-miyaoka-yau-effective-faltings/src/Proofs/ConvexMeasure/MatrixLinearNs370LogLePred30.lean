module

public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part3
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110}

abbrev IsLogLePred30 (d : ConvexMeasureNs62 A) (C : ℝ) : Prop := d.IsLogLePred30 C

structure IsRat (d : ConvexMeasureNs62 A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.ConvexMeasureReductionNs2 y
  mean : y.integrable_integral_eq_of_tendsto_lem = 0
  range : ConvexMeasureExactNs y R
  ht : d.D y ≤ B

theorem convex_measure_eq_lem_7694 (A : MatrixLinearNs110) : A.toConvexMeasureNs210.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.toConvexMeasureNs210.IsDense := convex_measure_eq_lem_7694 A

theorem convex_measure_eq_lem_2252 (A : MatrixLinearNs110) : mass_2 (A.M.Sub Unit) = 1 := A.mass
theorem convex_measure_eq_lem_3732 (P) (g : convexMeasureDef_312) (y : A.M.F) : A.primeDef_126 P (g • y) = g • A.primeDef_126 P y := MatrixLinearNs110.convex_measure_eq_lem_7158 P g y
theorem convex_measure_eq_lem_1674 (P) (y : A.M.F) : (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem ∧ norm_integral_eq_of_measurable_lem (A.primeDef_126 P y) = norm_integral_eq_of_measurable_lem y :=
  ⟨MatrixLinearNs110.convex_measure_eq_lem_1674 P y, MatrixLinearNs110.convex_measure_eq_lem_3584 P y⟩
theorem convex_measure_le_lem_2554 (P) (y z : A.M.F) : dist (A.primeDef_126 P y) (A.primeDef_126 P z) ≤ dist y z := by
  simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul y z
theorem convex_measure_prop_lem_1016 (P) {y : A.M.F} {δ R : ℝ} :
    (ConvexMeasureExactNs y R → ConvexMeasureExactNs (A.primeDef_126 P y) R) ∧ (IsConvexMeasureEqPred84 y δ R → IsConvexMeasureEqPred84 (A.primeDef_126 P y) δ R) :=
  convex_measure_prop_lem_1216 _ (A.convex_measure_eq_lem_6836 P) (A.witt_subspace_eq_of_prime_lem_12 P)
theorem convex_measure_eq_lem_3152 (P) {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) : A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) = IsMvpolyPolyIdealEqZeroPred12 (A.res P) Z :=
  A.witt_subspace_eq_of_prime_lem_82 P (convex_measure_eq_lem_3392 h)
theorem convex_measure_exists_lem_168 (P) (I : Finset CombinatoricsGraphNs16) : A.primeDef_126 P (convexMeasureDef_424 A.toConvexMeasureNs210 I) = convexMeasureDef_424 (A.res P) I :=
  A.witt_subspace_eq_of_prime_lem_82 P (convex_measure_eq_lem_3806 I)
theorem convex_measure_exists_lem_76 {y : A.M.F} (h : A.ConvexMeasureReductionNs2 y) : ∃ I, ConvexMeasureConeNs26 I y :=
  h.convex_measure_exists_lem_58.imp fun I hI => convex_measure_prop_lem_890 fun t => ConvexMeasureNs826.matrix_linear_exists_lem_1358 (hI I subset_rfl t)
theorem convex_measure_eq_lem_3976 {y : A.M.F} (h : y.integrable_integral_eq_of_tendsto_lem = 0) : ConvexMeasureConeNs14 y := convex_measure_mem_lem_406 A.prod h

variable {d : ConvexMeasureNs62 A} {C : ℝ}
private theorem convex_measure_exists_lem_334 (y : A.M.F) (c : ℝ) : d.D (y.convex_measure_eq_lem_126 c) = d.D y := by simpa using d.convex_measure_eq_lem_1554 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem mvpoly_poly_eq_lem_20 (hA : IsLogLePred30 d C) : IsRat d 0 0 0 :=
  ⟨.mvpoly_poly_eq_lem_20, FilteredRingGrading.convex_measure_eq_zero_lem_854, ⟨FilteredRingGrading.convex_measure_lt_lem_302 (by simp), fun _ => FilteredRingGrading.convex_measure_le_lem_886⟩, d.witt_subspace_eq_lem_1384.le⟩
theorem g (hA : IsLogLePred30 d C) (h : IsRat d y R B) (g : convexMeasureDef_312) : IsRat d (g • y) R B :=
  ⟨h.fin.matrix_linear_eq_lem_120 g, (convex_measure_eq_lem_924 g y).2.trans h.mean, (convex_measure_prop_lem_1528 (δ := 0) g).1 h.range, (d.convex_measure_eq_lem_2552 g h.fin).trans_le h.ht⟩
theorem smul (hA : IsLogLePred30 d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [FilteredRingGrading.integral_le_lem_12, h.mean, mul_zero], h.range.smul c, by
    rw [← convex_measure_exists_lem_334 _ 0, d.convex_measure_eq_lem_1554]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem matrix_linear_eq_lem_3254 (hA : IsLogLePred30 d C) (h : A.ConvexMeasureReductionNs2 y) (hR : ConvexMeasureExactNs y R) : IsRat d y.matrix_linear_eq_lem_3254 (R + |y.integrable_integral_eq_of_tendsto_lem|) (d.D y) :=
  ⟨h.convex_measure_eq_lem_126 _, FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_2252 A) y, abs_neg y.integrable_integral_eq_of_tendsto_lem ▸ hR.convex_measure_eq_lem_126 _, (convex_measure_exists_lem_334 y _).le⟩
theorem convex_measure_le_lem_8 (hA : IsLogLePred30 d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (a + |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem|) B :=
  (matrix_linear_eq_lem_3254 hA (h.fin.convex_measure_le_lem_8 a) (convex_measure_eq_lem_1712 a y)).mono le_rfl ((d.convex_measure_eventually_lem_166 h.fin a).trans h.ht)
theorem convex_measure_prop_lem (hA : IsLogLePred30 d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.ConvexMeasureReductionNs2 w ∧ IsConvexMeasureEqPred84 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
  obtain ⟨θ, ⟨val_fld_6330, θ₁⟩, hD⟩ := d.convex_measure_exists_lem_156 h.fin hδ
  have step : ∀ a, ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have sum_ne_zero_of_abs_lem : dist ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) y ≤ 2 * δ := by
    have shift := FilteredRingGrading.sqrt_abs_le_lem_10 (convex_measure_eq_lem_2252 A) (y.convex_measure_prop_lem δ θ hδ) (-θ)
    have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) hδ y
    rw [convex_measure_eq_lem_2252 A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg val_fld_6330] at shift
    linarith [dist_triangle ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) (y.convex_measure_prop_lem δ θ hδ) y]
  refine ⟨_, (h.fin.convex_measure_prop_lem θ hδ).convex_measure_eq_lem_126 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, sum_ne_zero_of_abs_lem,
    (abs_le_lem_1176 (convex_measure_eq_lem_2252 A) _ h.mean).2.trans sum_ne_zero_of_abs_lem⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (convex_measure_exists_lem_334 _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem convex_measure_eq_of_sum_lem_30 (hA : IsLogLePred30 d C) {z : A.M.F} (h : A.ConvexMeasureReductionNs2 z) {ϑ : ℝ} (val_fld_2606 : 0 < ϑ) {r : ℕ} (hz : IsConvexMeasureEqPred84 z ϑ (r * ϑ)) :
    (∀ a, A.ConvexMeasureReductionNs2 (FilteredRingGrading.propIndicator (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (FilteredRingGrading.propIndicator (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .propIndicator (h.2 a), ?_⟩
  rw [ConvexMeasureNs62.D, ConvexMeasureNs1194.sum_integral_mem_lem_10 val_fld_2606 hz d.deg d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.convex_measure_eq_lem_822]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem log_prime_sum_exists_lem (hA : IsLogLePred30 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.ConvexMeasureReductionNs2 (y' ⊞₂ z') ∧ ConvexMeasureExactNs (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.primeDef_126 P (y' ⊞₂ z')) (A.primeDef_126 P y' ⊞₂ A.primeDef_126 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.primeDef_126 P y') (A.primeDef_126 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', polynomial_rings_eq_lem_7266, my, CoreArithmeticNs834, ny, -⟩ := hy.convex_measure_prop_lem hA hδ le_rfl
  obtain ⟨z', abelianHeightsDef_16, witt_subspace_eq_lem_2366, CombinatoricsGraphNs140, nz, -⟩ := hz.convex_measure_prop_lem hA hδ le_rfl
  have h_measurable_hyp : ConvexMeasureNs1194 y' δ S := ⟨my.1, my.2.mono hR⟩
  have witt_subspace_eq_lem_734 : ConvexMeasureNs1194 z' δ S := ⟨witt_subspace_eq_lem_2366.1, witt_subspace_eq_lem_2366.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)]
  have h_eq_hyp_2056 : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_measurable_hyp witt_subspace_eq_lem_734
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg h_eq_hyp_2056)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.suppSumDef P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.log_prime_eq_lem_8 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_measurable_hyp witt_subspace_eq_lem_734).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (MatrixLinearNs110.matrix_linear_le_lem_1636 ℓ y' z')
    simp only [ConvexMeasureNs62.logPrimeSumDef_4] at box
    simp only [mul_comm (A.suppSumDef _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.suppSumDef P y' z', ny, nz, polynomial_rings_eq_lem_7266.box abelianHeightsDef_16, (my.2.box witt_subspace_eq_lem_2366.2).mono (by linarith),
    by simpa using part ∅, fun P => MatrixLinearNs110.matrix_linear_le_lem_1636 P y' z',
    fun T => by linarith [part T, d.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box abelianHeightsDef_16)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.convex_measure_le_of_prime_lem_20 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_measurable_hyp witt_subspace_eq_lem_734 P
  refine ⟨gp, ?_⟩
  rw [abs_le_lem_16, abs_le_lem_16, MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
