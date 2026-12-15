module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29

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
  matrix_linear_eventually_lem_52 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => convexMeasureDef_34 (x i) y) atTop (𝓝 0) →
    (∀ i, D (x i) ≤ c) → D y ≤ c
structure ConvexMeasureNs190 (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  IsSumZmodLePred8 : ∀ x y, f x - f y ≤ N * convexMeasureDef_34 x y
namespace ConvexMeasureNs190
variable {N : ℝ} {f : L → ℝ} {x y : FilteredRingGrading L} {R : ℝ}
private theorem convex_measure_eq_lem_5326 (hf : ConvexMeasureNs190 N f) (x : FilteredRingGrading L) :
    Antitone fun a => f (x.step a) + N * val (x.step a) := fun a b h => by
  have := hf.IsSumZmodLePred8 (x.step b) (x.step a)
  rw [convex_measure_eq_lem_1834 (x.anti h)] at this
  linarith
theorem integrable_measurable_eq_lem_6 (hf : ConvexMeasureNs190 N f) (x : FilteredRingGrading L) : Measurable fun a => f (x.step a) := by
  convert (hf.convex_measure_eq_lem_5326 x).measurable.sub
    ((Antitone.measurable fun _ _ h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti h)).const_mul N) using 1
  ext; simp
theorem integrable_eq_lem_144 (hf : ConvexMeasureNs190 N f) (x : FilteredRingGrading L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  convert ((hf.convex_measure_eq_lem_5326 x).intervalIntegrable (a := a) (b := b)).sub
    ((integrable_eq_lem_226 x a b).const_mul N) using 1
  ext; simp
theorem integrable_supp_subset_lem_2 (hf : ConvexMeasureNs190 N f) (hx : ConvexMeasureExactNs x R) :
    (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := fun a ha =>
  ⟨lt_of_not_ge fun h => ha (by simp [hx.convex_measure_le_lem_3640 h, hf.top]),
    le_of_not_gt fun h => ha (by simp [hx.2 a h, hf.bot])⟩
theorem integrable_supp_integral_eq_lem (hf : ConvexMeasureNs190 N f) (hx : ConvexMeasureExactNs x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.integrable_supp_subset_lem_2 hx)).1
    (hf.integrable_eq_lem_144 x (-R) R).1
private theorem integral_eq_lem_62 (hf : ConvexMeasureNs190 N f) (hx : ConvexMeasureExactNs x R) :
    integralDef_30 (fun S => -f S) x = -∫ a, f (x.step a) := by
  have hi := hf.integrable_supp_integral_eq_lem hx
  rw [integralDef_30, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
  simp [hf.top, integral_neg, add_comm]
private theorem abs_integral_le_lem_14 (hf : ConvexMeasureNs190 N f) (hN : 0 ≤ N) (hm : mass_2 L = 1)
    (hx : ConvexMeasureExactNs x R) (hy : ConvexMeasureExactNs y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR := hx.tensor_liouville_le_lem_6 hm
  have e : ∀ z : FilteredRingGrading L, ConvexMeasureExactNs z R → ∫ a, f (z.step a) = ∫ a in -R..R, f (z.step a) := by
    intro z hz
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        Function.notMem_support.1 fun h' => ha (hf.integrable_supp_subset_lem_2 hz h')]
  rw [e x hx, e y hy, ← intervalIntegral.integral_sub (hf.integrable_eq_lem_144 x _ _)
    (hf.integrable_eq_lem_144 y _ _)]
  have hI := (hf.integrable_eq_lem_144 x (-R) R).sub (hf.integrable_eq_lem_144 y (-R) R)
  have hV := ((integrable_eq_lem_226 y (-R) R).sub
    (integrable_eq_lem_226 x _ _)).const_mul N
  calc _ ≤ ∫ a in -R..R, N * (val (y.step a) - val (x.step a)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith) hI.abs hV fun a _ => ?_)
        have h₂ := hf.IsSumZmodLePred8 (y.step a) (x.step a)
        rw [convex_measure_le_lem_2826] at h₂
        rw [← convex_measure_eq_lem_1834 (h a), abs_le]
        constructor <;> linarith [hf.IsSumZmodLePred8 (x.step a) (y.step a)]
    _ ≤ N * dist y x := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_le_lem_110 hm hR hx hy) hN
theorem integral_le_lem_116 (hf : ConvexMeasureNs190 N f) (hN : 0 ≤ N) (hm : mass_2 L = 1) (hx : ConvexMeasureExactNs x R)
    (hy : ConvexMeasureExactNs y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.tensor_liouville_le_lem_6 hm
  have key : ∀ δ (hδ : 0 < δ), ∫ a, f ((x ⊞₂ y).step a) ≤
      (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := fun δ hδ => by
    have core_arithmetic_eq_lem_9530 := hx.convex_measure_prop_lem hδ; have wittSubspaceDef_1018 := hy.convex_measure_prop_lem hδ
    have hc := convex_measure_le_lem_4060 (fun S => -f S) (by simp [hf.bot])
      (fun a b => by linarith [hf.sub a b]) (hx.convex_measure_finite_lem_6 hδ) (hy.convex_measure_finite_lem_6 hδ)
    rw [integral_eq_lem_62 hf core_arithmetic_eq_lem_9530, integral_eq_lem_62 hf wittSubspaceDef_1018, integral_eq_lem_62 hf (core_arithmetic_eq_lem_9530.convex_measure_eq_lem_7608 wittSubspaceDef_1018)] at hc
    have d : ∀ z : FilteredRingGrading L, N * dist z (z.convex_measure_prop_lem δ 0 hδ) ≤ N * δ := fun z =>
      mul_le_mul_of_nonneg_left (by simpa [hm] using convex_measure_le_lem_3330 hδ z) hN
    have e₁ := hf.abs_integral_le_lem_14 hN hm core_arithmetic_eq_lem_9530 (hx.convex_measure_le_lem_586 (by linarith)) (convex_measure_le_lem_1326 hδ x)
    have e₂ := hf.abs_integral_le_lem_14 hN hm wittSubspaceDef_1018 (hy.convex_measure_le_lem_586 (by linarith)) (convex_measure_le_lem_1326 hδ y)
    have e₃ := hf.abs_integral_le_lem_14 hN hm (core_arithmetic_eq_lem_9530.convex_measure_eq_lem_7608 wittSubspaceDef_1018) ((hx.convex_measure_eq_lem_7608 hy).convex_measure_le_lem_586 (by linarith))
      (convex_measure_le_lem_3950 (convex_measure_le_lem_1326 hδ x) (convex_measure_le_lem_1326 hδ y))
    have d₃ := mul_le_mul_of_nonneg_left (convex_measure_eq_lem_7224 x y (x.convex_measure_prop_lem δ 0 hδ) (y.convex_measure_prop_lem δ 0 hδ)) hN
    rw [abs_le] at e₁ e₂ e₃
    linarith [d x, d y]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (4 * N)
  linarith [key δ hδ]
end ConvexMeasureNs190
def IsConvexMeasureLePred112 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * convexMeasureDef_34 x y)
theorem mono_le_lem_18 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : IsConvexMeasureLePred112 D N x ≤ D x :=
  (iInf_le (fun y => D y + ENNReal.ofReal (N * convexMeasureDef_34 x y)) x).trans (by simp [convex_measure_eq_zero_lem_548])
theorem mono_eq_lem_122 (D : L → ℝ≥0∞) (x : L) : Monotone fun N => IsConvexMeasureLePred112 D N x := fun _ _ h =>
  iInf_mono fun y => add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (convex_measure_le_lem_3026 x y)))
theorem convex_measure_le_lem_542 (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    IsConvexMeasureLePred112 D N x ≤ IsConvexMeasureLePred112 D N x' + ENNReal.ofReal (N * convexMeasureDef_34 x x') := by
  rw [IsConvexMeasureLePred112, IsConvexMeasureLePred112, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [convex_measure_eq_zero_lem_780 x x' y]) N.cast_nonneg
namespace ConvexMeasureNs1048
variable {D : L → ℝ≥0∞}
theorem convex_measure_ne_lem_18 (hD : ConvexMeasureNs1048 D) (N : ℕ) (x : L) : IsConvexMeasureLePred112 D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * convexMeasureDef_34 x y)) ⊥)
private theorem convex_measure_le_lem_1986 (hD : ConvexMeasureNs1048 D) (N : ℕ) (x x' : L) :
    IsConvexMeasureLePred112 D N (x ⊔ x') + IsConvexMeasureLePred112 D N (x ⊓ x') ≤ IsConvexMeasureLePred112 D N x + IsConvexMeasureLePred112 D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' =>
    (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ENNReal.ofReal_add
    (mul_nonneg N.cast_nonneg (convex_measure_le_lem_3026 _ _)) (mul_nonneg N.cast_nonneg (convex_measure_le_lem_3026 _ _)),
    ← mul_add]
  refine add_le_add (hD.sub y y') ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (core_arithmetic_le_lem_3204 x y x' y') N.cast_nonneg)).trans ?_)
  rw [mul_add]; exact ENNReal.ofReal_add_le
theorem convex_measure_eq_lem_3998 (hD : ConvexMeasureNs1048 D) (N : ℕ) : ConvexMeasureNs190 N fun x => (IsConvexMeasureLePred112 D N x).toReal where
  bot := by simp only [le_zero_iff.1 ((mono_le_lem_18 D N ⊥).trans_eq hD.bot), ENNReal.toReal_zero]
  top := by simp only [le_zero_iff.1 ((mono_le_lem_18 D N ⊤).trans_eq hD.top), ENNReal.toReal_zero]
  sub a b := by
    have t := hD.convex_measure_ne_lem_18 N
    rw [← ENNReal.toReal_add (t _) (t _)]
    exact ENNReal.toReal_le_add (hD.convex_measure_le_lem_1986 N a b) (t _) (t _)
  IsSumZmodLePred8 a b := by
    have h := ENNReal.toReal_le_add (convex_measure_le_lem_542 D N a b) (hD.convex_measure_ne_lem_18 N b)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (convex_measure_le_lem_3026 a b))] at h
    linarith
theorem abs_eq_lem_474 (hD : ConvexMeasureNs1048 D) (x : L) : ⨆ N, IsConvexMeasureLePred112 D N x = D x := by
  set c := ⨆ N, IsConvexMeasureLePred112 D N x
  refine le_antisymm (iSup_le fun N => mono_le_lem_18 D N x)
    (ENNReal.le_of_forall_pos_le_add fun ε hε hc => ?_)
  have := fun N : ℕ => iInf_lt_iff.1 ((le_iSup (fun N => IsConvexMeasureLePred112 D N x) N).trans_lt
    (ENNReal.lt_add_right hc.ne (ENNReal.coe_ne_zero.2 hε.ne')))
  choose y hy using this
  refine hD.matrix_linear_eventually_lem_52 y x _ ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => convex_measure_le_lem_3026 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (c + ε).toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg N.cast_nonneg (convex_measure_le_lem_3026 _ _))
    (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩)).1
    (le_add_self.trans_lt (hy N))
  rw [convex_measure_le_lem_2826, le_div_iff₀ (by positivity)]
  linarith
private theorem measurable_eq_lem_98 (hD : ConvexMeasureNs1048 D) (N : ℕ) (x : FilteredRingGrading L) :
    Measurable fun a => IsConvexMeasureLePred112 D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal, hD.convex_measure_ne_lem_18] using
    ((hD.convex_measure_eq_lem_3998 N).integrable_measurable_eq_lem_6 x).ennreal_ofReal
theorem integrable_measurable_eq_lem_6 (hD : ConvexMeasureNs1048 D) (x : FilteredRingGrading L) : Measurable fun a => D (x.step a) := by
  simpa only [hD.abs_eq_lem_474] using Measurable.iSup fun N => hD.measurable_eq_lem_98 N x
private theorem integral_eq_lem_150 (hD : ConvexMeasureNs1048 D) (N : ℕ) {x : FilteredRingGrading L} {R : ℝ} (hx : ConvexMeasureExactNs x R) :
    ∫⁻ a, IsConvexMeasureLePred112 D N (x.step a) = ENNReal.ofReal (∫ a, (IsConvexMeasureLePred112 D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.convex_measure_eq_lem_3998 N).integrable_supp_integral_eq_lem hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, hD.convex_measure_ne_lem_18]
theorem integral_le_lem_60 (hD : ConvexMeasureNs1048 D) (hm : mass_2 L = 1) {x y : FilteredRingGrading L} {R : ℝ}
    (hx : ConvexMeasureExactNs x R) (hy : ConvexMeasureExactNs y R) :
    ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have e : ∀ z : FilteredRingGrading L, ∫⁻ a, D (z.step a) = ⨆ N, ∫⁻ a, IsConvexMeasureLePred112 D N (z.step a) := fun z => by
    simp_rw [← hD.abs_eq_lem_474]
    exact lintegral_iSup (fun N => hD.measurable_eq_lem_98 N z) fun N M h a => mono_eq_lem_122 D _ h
  rw [e, e, e]
  refine iSup_le fun N => le_trans ?_ (add_le_add (le_iSup _ N) (le_iSup _ N))
  rw [hD.integral_eq_lem_150 N (hx.convex_measure_eq_lem_7608 hy), hD.integral_eq_lem_150 N hx, hD.integral_eq_lem_150 N hy]
  exact (ENNReal.ofReal_le_ofReal
    ((hD.convex_measure_eq_lem_3998 N).integral_le_lem_116 (Nat.cast_nonneg N) hm hx hy)).trans ENNReal.ofReal_add_le
end ConvexMeasureNs1048

end PlacedTensorLiouville.MatrixLinearNs370
