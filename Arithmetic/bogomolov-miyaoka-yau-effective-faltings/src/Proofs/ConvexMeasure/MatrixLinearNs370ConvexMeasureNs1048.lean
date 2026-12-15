module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart6

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 FilteredRingGrading ConvexMeasureNs2062

variable {L : Type*} [CoreArithmeticExtendNs4 L]

structure ConvexMeasureNs1048 (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  matrix_linear_eventually_lem_52 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => convexMeasureDef_34 (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure ConvexMeasureNs190 (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  IsSumZmodLePred8 : ∀ x y, f x - f y ≤ N * convexMeasureDef_34 x y

namespace ConvexMeasureNs190
variable {N : ℝ} {f : L → ℝ} {x y : FilteredRingGrading L} {R : ℝ}

private theorem convex_measure_eq_lem_5326 (hf : ConvexMeasureNs190 N f) (x : FilteredRingGrading L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.IsSumZmodLePred8 (x.step b) (x.step a)
  rw [convex_measure_eq_lem_1834 (x.anti hab)] at h
  dsimp only
  linarith

private theorem measurable_eq_lem_154 (x : FilteredRingGrading L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti h)

theorem integrable_measurable_eq_lem_6 (hf : ConvexMeasureNs190 N f) (x : FilteredRingGrading L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.convex_measure_eq_lem_5326 x).measurable.fun_sub ((measurable_eq_lem_154 x).measurable.const_mul N)

theorem integrable_eq_lem_144 (hf : ConvexMeasureNs190 N f) (x : FilteredRingGrading L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.convex_measure_eq_lem_5326 x).intervalIntegrable.sub ((integrable_eq_lem_226 x a b).const_mul N)

theorem integrable_supp_subset_lem_2 (hf : ConvexMeasureNs190 N f) (hx : ConvexMeasureExactNs x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.convex_measure_le_lem_3640 h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem integrable_supp_integral_eq_lem (hf : ConvexMeasureNs190 N f) (hx : ConvexMeasureExactNs x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.integrable_supp_subset_lem_2 hx)).1 (hf.integrable_eq_lem_144 x (-R) R).1

private theorem integral_eq_lem_62 (hf : ConvexMeasureNs190 N f) (hx : ConvexMeasureExactNs x R) :
    integralDef_30 (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [integralDef_30, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.integrable_supp_integral_eq_lem hx).integrableOn
    (hf.integrable_supp_integral_eq_lem hx).integrableOn]

private theorem abs_integral_le_lem_14 (hf : ConvexMeasureNs190 N f) (hN : 0 ≤ N) (hm : mass_2 L = 1) (hx : ConvexMeasureExactNs x R)
    (hy : ConvexMeasureExactNs y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.tensor_liouville_le_lem_6 hm]
  have hi := (integrable_eq_lem_226 y (-R) R).sub (integrable_eq_lem_226 x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.integrable_supp_subset_lem_2 hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.integrable_supp_subset_lem_2 hy),
    ← intervalIntegral.integral_sub (hf.integrable_eq_lem_144 x _ _) (hf.integrable_eq_lem_144 y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_le_lem_110 hm (hx.tensor_liouville_le_lem_6 hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.IsSumZmodLePred8 (x.step a) (y.step a)
  have h₂ := hf.IsSumZmodLePred8 (y.step a) (x.step a)
  rw [convex_measure_le_lem_2826] at h₂
  rw [convex_measure_eq_lem_1834 (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem integral_le_lem_116 (hf : ConvexMeasureNs190 N f) (hN : 0 ≤ N) (hm : mass_2 L = 1) (hx : ConvexMeasureExactNs x R) (hy : ConvexMeasureExactNs y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.tensor_liouville_le_lem_6 hm
  have key : ∀ δ > 0, ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.convex_measure_prop_lem hδ
    have hy' := hy.convex_measure_prop_lem hδ
    have fin := convex_measure_le_lem_4060 (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.convex_measure_finite_lem_6 hδ) (hy.convex_measure_finite_lem_6 hδ)
    rw [hf.integral_eq_lem_62 hx', hf.integral_eq_lem_62 hy', hf.integral_eq_lem_62 (hx'.convex_measure_eq_lem_7608 hy')] at fin
    have derivDef_58 : dist x (x.convex_measure_prop_lem δ 0 hδ) ≤ δ := by simpa [hm] using convex_measure_le_lem_3330 (θ := 0) hδ x
    have matrix_exists_lem_224 : dist y (y.convex_measure_prop_lem δ 0 hδ) ≤ δ := by simpa [hm] using convex_measure_le_lem_3330 (θ := 0) hδ y
    have cont_sum_eq_lem_2 := (convex_measure_eq_lem_7224 x y _ _).trans (add_le_add derivDef_58 matrix_exists_lem_224)
    have ex := hf.abs_integral_le_lem_14 hN hm hx' (hx.convex_measure_le_lem_586 (by linarith)) (convex_measure_le_lem_1326 hδ x)
    have mvpolyPolyMvpolyDef_202 := hf.abs_integral_le_lem_14 hN hm hy' (hy.convex_measure_le_lem_586 (by linarith)) (convex_measure_le_lem_1326 hδ y)
    have artin_galois_le_lem_2990 := hf.abs_integral_le_lem_14 hN hm (hx'.convex_measure_eq_lem_7608 hy') ((hx.convex_measure_eq_lem_7608 hy).convex_measure_le_lem_586 (by linarith))
      (convex_measure_le_lem_3950 (convex_measure_le_lem_1326 hδ x) (convex_measure_le_lem_1326 hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 mvpolyPolyMvpolyDef_202).2, (abs_le.1 artin_galois_le_lem_2990).1, mul_le_mul_of_nonneg_left derivDef_58 hN,
      mul_le_mul_of_nonneg_left matrix_exists_lem_224 hN, mul_le_mul_of_nonneg_left cont_sum_eq_lem_2 hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end ConvexMeasureNs190

def IsConvexMeasureLePred112 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * convexMeasureDef_34 x y)

theorem mono_le_lem_18 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : IsConvexMeasureLePred112 D N x ≤ D x :=
  iInf_le_of_le x (by simp [convex_measure_eq_zero_lem_548])

theorem mono_eq_lem_122 (D : L → ℝ≥0∞) (x : L) : Monotone fun N => IsConvexMeasureLePred112 D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact abs_le_lem_1190 x y

private theorem convex_measure_eq_lem_446 (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * convexMeasureDef_34 x y + N * convexMeasureDef_34 x' y') =
    ENNReal.ofReal (N * convexMeasureDef_34 x y) + ENNReal.ofReal (N * convexMeasureDef_34 x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (abs_le_lem_1190 _ _)) (mul_nonneg N.cast_nonneg (abs_le_lem_1190 _ _))

theorem convex_measure_le_lem_542 (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    IsConvexMeasureLePred112 D N x ≤ IsConvexMeasureLePred112 D N x' + ENNReal.ofReal (N * convexMeasureDef_34 x x') := by
  rw [IsConvexMeasureLePred112, IsConvexMeasureLePred112, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← convex_measure_eq_lem_446, ← mul_add, add_comm (convexMeasureDef_34 x' y)]
  gcongr
  exact convex_measure_eq_zero_lem_780 x x' y

namespace ConvexMeasureNs1048
variable {D : L → ℝ≥0∞}

theorem convex_measure_ne_lem_18 (hD : ConvexMeasureNs1048 D) (N : ℕ) (x : L) : IsConvexMeasureLePred112 D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * convexMeasureDef_34 x y)) ⊥)

private theorem convex_measure_le_lem_1986 (hD : ConvexMeasureNs1048 D) (N : ℕ) (x x' : L) :
    IsConvexMeasureLePred112 D N (x ⊔ x') + IsConvexMeasureLePred112 D N (x ⊓ x') ≤ IsConvexMeasureLePred112 D N x + IsConvexMeasureLePred112 D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← convex_measure_eq_lem_446, ← convex_measure_eq_lem_446, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3204 x y x' y') N.cast_nonneg))

theorem convex_measure_eq_lem_3998 (hD : ConvexMeasureNs1048 D) (N : ℕ) : ConvexMeasureNs190 N fun x => (IsConvexMeasureLePred112 D N x).toReal where
  bot := by rw [le_zero_iff.1 ((mono_le_lem_18 D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((mono_le_lem_18 D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.convex_measure_ne_lem_18 N _) (hD.convex_measure_ne_lem_18 N _),
      ← ENNReal.toReal_add (hD.convex_measure_ne_lem_18 N _) (hD.convex_measure_ne_lem_18 N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.convex_measure_ne_lem_18 N _, hD.convex_measure_ne_lem_18 N _⟩) (hD.convex_measure_le_lem_1986 N x y)
  IsSumZmodLePred8 x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.convex_measure_ne_lem_18 N _, ENNReal.ofReal_ne_top⟩)
      (convex_measure_le_lem_542 D N x y)
    rw [ENNReal.toReal_add (hD.convex_measure_ne_lem_18 N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (abs_le_lem_1190 _ _))] at h
    linarith

theorem abs_eq_lem_474 (hD : ConvexMeasureNs1048 D) (x : L) : ⨆ N, IsConvexMeasureLePred112 D N x = D x := by
  refine le_antisymm (iSup_le fun N => mono_le_lem_18 D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => IsConvexMeasureLePred112 D N x) N).trans_lt hc)
  refine hD.matrix_linear_eventually_lem_52 y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => abs_le_lem_1190 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, convex_measure_le_lem_2826]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)

private theorem measurable_eq_lem_98 (hD : ConvexMeasureNs1048 D) (N : ℕ) (x : FilteredRingGrading L) :
    Measurable fun a => IsConvexMeasureLePred112 D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.convex_measure_ne_lem_18 N _)] using ((hD.convex_measure_eq_lem_3998 N).integrable_measurable_eq_lem_6 x).ennreal_ofReal

theorem integrable_measurable_eq_lem_6 (hD : ConvexMeasureNs1048 D) (x : FilteredRingGrading L) : Measurable fun a => D (x.step a) := by
  simpa [hD.abs_eq_lem_474] using Measurable.iSup fun N => hD.measurable_eq_lem_98 N x

private theorem integral_eq_lem_150 (hD : ConvexMeasureNs1048 D) (N : ℕ) {x : FilteredRingGrading L} {R : ℝ} (hx : ConvexMeasureExactNs x R) :
    ∫⁻ a, IsConvexMeasureLePred112 D N (x.step a) = ENNReal.ofReal (∫ a, (IsConvexMeasureLePred112 D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.convex_measure_eq_lem_3998 N).integrable_supp_integral_eq_lem hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.convex_measure_ne_lem_18 N _)]

theorem integral_le_lem_60 (hD : ConvexMeasureNs1048 D) (hm : mass_2 L = 1) {x y : FilteredRingGrading L} {R : ℝ} (hx : ConvexMeasureExactNs x R)
    (hy : ConvexMeasureExactNs y R) : ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((x ⊞₂ y).step a) = ⨆ N, ∫⁻ a, IsConvexMeasureLePred112 D N ((x ⊞₂ y).step a) := by
    rw [← lintegral_iSup (fun N => hD.measurable_eq_lem_98 N _) fun _ _ h a => mono_eq_lem_122 D _ h]
    simp only [hD.abs_eq_lem_474]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => mono_le_lem_18 D N _) (lintegral_mono fun a => mono_le_lem_18 D N _))
  rw [hD.integral_eq_lem_150 N hx, hD.integral_eq_lem_150 N hy, hD.integral_eq_lem_150 N (hx.convex_measure_eq_lem_7608 hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.convex_measure_eq_lem_3998 N).integral_le_lem_116 N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le

end ConvexMeasureNs1048

end PlacedTensorLiouville.MatrixLinearNs370
