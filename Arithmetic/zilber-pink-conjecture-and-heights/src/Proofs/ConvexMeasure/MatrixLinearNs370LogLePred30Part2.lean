module
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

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
  ⟨fun ι _ => Set.eq_univ_of_forall fun S ε hε => A.dense ι S ε hε,
    ⟨2, by norm_num, by norm_num⟩⟩

instance : A.toConvexMeasureNs210.IsDense := convex_measure_eq_lem_7694 A

theorem convex_measure_eq_lem_2252 (A : MatrixLinearNs110) : mass_2 (A.M.Sub Unit) = 1 := ConvexMeasureNs826.sum_mem_lem_2074.trans A.mass

theorem convex_measure_eq_lem_3732 (P) (g : convexMeasureDef_312) (y : A.M.F) : A.primeDef_126 P (g • y) = g • A.primeDef_126 P y :=
  MatrixLinearNs110.convex_measure_eq_lem_7158 P g y

theorem convex_measure_eq_lem_1674 (P) (y : A.M.F) : (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem ∧ norm_integral_eq_of_measurable_lem (A.primeDef_126 P y) = norm_integral_eq_of_measurable_lem y :=
  ⟨MatrixLinearNs110.convex_measure_eq_lem_1674 P y, MatrixLinearNs110.convex_measure_eq_lem_3584 P y⟩

theorem convex_measure_le_lem_2554 (P) (y z : A.M.F) : dist (A.primeDef_126 P y) (A.primeDef_126 P z) ≤ dist y z := by
  simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul y z

theorem convex_measure_prop_lem_1016 (P) {y : A.M.F} {δ R : ℝ} :
    (ConvexMeasureExactNs y R → ConvexMeasureExactNs (A.primeDef_126 P y) R) ∧ (IsConvexMeasureEqPred84 y δ R → IsConvexMeasureEqPred84 (A.primeDef_126 P y) δ R) :=
  convex_measure_prop_lem_1216 (A.red P) (A.convex_measure_eq_lem_6836 P) (A.witt_subspace_eq_of_prime_lem_12 P)

theorem convex_measure_eq_lem_3152 (P) {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) :
    A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) = IsMvpolyPolyIdealEqZeroPred12 (A.res P) Z :=
  MatrixLinearNs110.convex_measure_eq_lem_842 P (convex_measure_eq_lem_3392 h)

theorem convex_measure_exists_lem_168 (P) (I : Finset CombinatoricsGraphNs16) : A.primeDef_126 P (convexMeasureDef_424 A.toConvexMeasureNs210 I) = convexMeasureDef_424 (A.res P) I :=
  MatrixLinearNs110.convex_measure_eq_lem_842 P (convex_measure_eq_lem_3806 I)

theorem convex_measure_exists_lem_76 {y : A.M.F} (h : A.ConvexMeasureReductionNs2 y) : ∃ I, ConvexMeasureConeNs26 I y := by
  obtain ⟨I, hI⟩ := h.convex_measure_exists_lem_58
  refine ⟨I, fun g I' hg hd => FilteredRingGrading.ext (funext fun a => ?_)⟩
  exact CoreArithmeticNs170.Hom.matrix_linear_eq_lem_8108 _ (ψ := CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _)
    (fun U hU => convex_measure_eq_of_disjoint_lem_42 hg hd.symm hU) (hI I le_rfl a)

theorem convex_measure_eq_lem_3976 {y : A.M.F} (h : y.integrable_integral_eq_of_tendsto_lem = 0) : ConvexMeasureConeNs14 y := fun p hp => by
  have e := FilteredRingGrading.convex_measure_eq_lem_3122 (convex_measure_eq_lem_2252 A) y p
  rw [A.prime_eq_zero_lem_10 p hp, convex_measure_eq_zero_lem_128, h, zero_mul] at e
  linarith

variable {d : ConvexMeasureNs62 A} {C : ℝ}
private theorem convex_measure_exists_lem_334 (y : A.M.F) (c : ℝ) : d.D (y.convex_measure_eq_lem_126 c) = d.D y := by
  simpa using d.convex_measure_eq_lem_1554 1 c y

private theorem abs_le_lem_2464 (w y : A.M.F) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : |w.integrable_integral_eq_of_tendsto_lem| ≤ dist w y := by
  have e := FilteredRingGrading.convex_measure_le_lem_2794 (convex_measure_eq_lem_2252 A) w y
  rw [hy, sub_zero] at e
  exact abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist w.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254)]) dist_nonneg)

namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩

theorem mvpoly_poly_eq_lem_20 (hA : IsLogLePred30 d C) : IsRat d 0 0 0 := by
  have e := FilteredRingGrading.integral_le_lem_12 0 (0 : A.M.F)
  rw [CoreArithmeticNs3666.zero_smul'] at e
  refine ⟨MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, by simpa using e, ⟨?_, fun a ha => ?_⟩, d.witt_subspace_eq_lem_1384.le⟩ <;>
    simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, *]

theorem g (hA : IsLogLePred30 d C) (h : IsRat d y R B) (g : convexMeasureDef_312) : IsRat d (g • y) R B :=
  ⟨h.fin.matrix_linear_eq_lem_120 g, (A.toConvexMeasureNs210.convex_measure_eq_lem_6816 g y).trans h.mean,
    (convex_measure_prop_lem_1528 (δ := 0) g).1 h.range, (d.convex_measure_eq_lem_2552 g h.fin).trans_le h.ht⟩

theorem smul (hA : IsLogLePred30 d C) (h : IsRat d y R B) (c : ℝ≥0) :
    IsRat d (c • y) (c * R) (c * B) := by
  refine ⟨h.fin.smul c, by rw [FilteredRingGrading.integral_le_lem_12, h.mean, mul_zero], h.range.smul c, ?_⟩
  simpa using mul_le_mul_of_nonneg_left h.ht c.2 |>.trans_eq' (d.convex_measure_eq_lem_1554 c 0 y).symm

theorem matrix_linear_eq_lem_3254 (hA : IsLogLePred30 d C) (h : A.ConvexMeasureReductionNs2 y) (hR : ConvexMeasureExactNs y R) :
    IsRat d y.matrix_linear_eq_lem_3254 (R + |y.integrable_integral_eq_of_tendsto_lem|) (d.D y) :=
  ⟨h.convex_measure_eq_lem_126 _, FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_2252 A) y,
    by have e := hR.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem); rwa [abs_neg] at e, (convex_measure_exists_lem_334 y _).le⟩

theorem convex_measure_le_lem_8 (hA : IsLogLePred30 d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (a + |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem|) B :=
  ⟨(h.fin.convex_measure_le_lem_8 a).convex_measure_eq_lem_126 _, FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_2252 A) _,
    by have e := (convex_measure_eq_lem_1712 a y).convex_measure_eq_lem_126 (-(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem); rwa [abs_neg] at e,
    (convex_measure_exists_lem_334 _ _).trans_le ((d.convex_measure_eventually_lem_166 h.fin a).trans h.ht)⟩

theorem convex_measure_prop_lem (hA : IsLogLePred30 d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ)
    (hR : R + 2 * δ ≤ R') :
    ∃ w, A.ConvexMeasureReductionNs2 w ∧ IsConvexMeasureEqPred84 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧
      |w.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hD⟩ := d.convex_measure_exists_lem_156 h.fin hδ
  have hm := convex_measure_eq_lem_2252 A
  have st : ∀ a, ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)).step a =
    y.step (θ + δ * ⌈a / δ⌉) := by simp
  have hl := Int.ceil_lt_add_one (-R' / δ)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at hl
  have d₁ := FilteredRingGrading.sqrt_abs_le_lem_10 hm (y.convex_measure_prop_lem δ θ hδ) (-θ)
  have d₂ := FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) hδ y
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at d₂
  rw [abs_neg, abs_of_nonneg hθ.1] at d₁
  have sum_ne_zero_of_abs_lem := (dist_triangle _ _ y).trans (add_le_add d₁.le d₂)
  refine ⟨_, (h.fin.convex_measure_prop_lem θ hδ).convex_measure_eq_lem_126 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    (convex_measure_exists_lem_334 _ _).trans_le (hD.trans h.ht), by linarith [hθ.2],
    (abs_le_lem_2464 _ y h.mean).trans (by linarith [hθ.2])⟩
  · rw [st, st, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · exact (st _).trans (top_unique (h.range.1 ▸ y.anti (by linarith [hθ.2])))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (st a).trans (h.range.2 _ (by linarith [hθ.1]))

end IsRat
theorem convex_measure_eq_of_sum_lem_30 (hA : IsLogLePred30 d C) {z : A.M.F} (h : A.ConvexMeasureReductionNs2 z) {ϑ : ℝ} (val_fld_2606 : 0 < ϑ) {r : ℕ}
    (hz : IsConvexMeasureEqPred84 z ϑ (r * ϑ)) :
    (∀ a, A.ConvexMeasureReductionNs2 (FilteredRingGrading.propIndicator (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (FilteredRingGrading.propIndicator (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator (h.2 a), ?_⟩
  simp only [ConvexMeasureNs62.convex_measure_eq_lem_822, Finset.sum_neg_distrib, mul_neg]
  rw [ConvexMeasureNs62.D, (show ConvexMeasureNs1194 z ϑ (r * ϑ) from ⟨hz.1, hz.2⟩).sum_integral_mem_lem_10 val_fld_2606 d.deg d.matrix_linear_eq_zero_lem_1686
    d.matrix_log_prime_eq_zero_lem le_rfl, neg_inj]
  congr 1
  refine Finset.sum_bij (fun v _ => ((v : ℕ) : ℤ) + 1 - r) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) (fun v _ => by push_cast; ring_nf) <;> (try simp only [Finset.mem_Ioc] at *)
  · omega
  · exact Fin.ext (by omega)
  · exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩

theorem log_prime_sum_exists_lem (hA : IsLogLePred30 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B)
    (hz : IsRat d z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.ConvexMeasureReductionNs2 (y' ⊞₂ z') ∧
      ConvexMeasureExactNs (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes,
        ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.primeDef_126 P (y' ⊞₂ z')) (A.primeDef_126 P y' ⊞₂ A.primeDef_126 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.primeDef_126 P y') (A.primeDef_126 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', polynomial_rings_eq_lem_7266, my, CoreArithmeticNs834, matrix_exists_lem_224, -⟩ := hy.convex_measure_prop_lem hA hδ le_rfl
  obtain ⟨z', abelianHeightsDef_16, witt_subspace_eq_lem_2366, CombinatoricsGraphNs140, mvpoly_poly_tot_deg_le_lem_236, -⟩ := hz.convex_measure_prop_lem hA hδ le_rfl
  have h_step_hyp_1772 : ConvexMeasureNs1194 y' δ S := ⟨my.1, my.2.mono hR⟩
  have IsPolyCardExistsPred : ConvexMeasureNs1194 z' δ S := ⟨witt_subspace_eq_lem_2366.1, witt_subspace_eq_lem_2366.2.mono hR'⟩
  have h_step_hyp_14068 := hy.range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
  have box := hA.box y' z' δ S hδ (by linarith) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_1772 IsPolyCardExistsPred
  have hS : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have diff_on_diff_exists_lem_8 := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hS).trans
    (sub_le_self _ one_pos.le)) (mul_nonneg hA.nonneg (by linarith : 0 ≤ S))
  have col := fun ℓ : Nat.Primes =>
    mul_nonneg (Real.log_natCast_nonneg ℓ) (MatrixLinearNs110.matrix_linear_le_lem_1636 ℓ y' z')
  have hT := fun T => (d.log_prime_eq_lem_8 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_1772 IsPolyCardExistsPred).sum_le_tsum T fun ℓ _ => col ℓ
  have h0 := hT ∅
  rw [Finset.sum_empty] at h0
  simp only [ConvexMeasureNs62.logPrimeSumDef_4] at box
  refine ⟨y', z', fun P => A.suppSumDef P y' z', matrix_exists_lem_224, mvpoly_poly_tot_deg_le_lem_236, polynomial_rings_eq_lem_7266.box abelianHeightsDef_16, (my.2.box witt_subspace_eq_lem_2366.2).mono (by linarith),
    by linarith, fun P => MatrixLinearNs110.matrix_linear_le_lem_1636 P _ _, fun T => ?_, fun P => ?_⟩
  · simp only [mul_comm (A.suppSumDef _ y' z')]
    linarith [hT T, d.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box abelianHeightsDef_16)]
  · obtain ⟨h₁, h₂⟩ := d.convex_measure_le_of_prime_lem_20 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_1772 IsPolyCardExistsPred P
    refine ⟨h₁, ?_⟩
    rw [abs_le_lem_16, abs_le_lem_16, MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584]
    linarith

end PlacedTensorLiouville.MatrixLinearNs370
