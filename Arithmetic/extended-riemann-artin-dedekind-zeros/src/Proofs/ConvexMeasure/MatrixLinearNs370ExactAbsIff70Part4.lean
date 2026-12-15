module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart32
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEq248

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

section Exact
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem abs_iff_lem_70 {z : FilteredRingGrading L} {R : ℝ} : ConvexMeasureExactNs z R ↔ z.ConvexMeasureNs78 R :=
  ⟨fun h => ⟨fun _ ha => top_unique (h.1.symm.le.trans (z.anti ha)), h.2⟩,
    fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem ConvexMeasureExactNs.mono {z : FilteredRingGrading L} {R R' : ℝ} (h : ConvexMeasureExactNs z R) (hR : R ≤ R') : ConvexMeasureExactNs z R' :=
  abs_iff_lem_70.2 ((abs_iff_lem_70.1 h).mono hR)
theorem ConvexMeasureExactNs.convex_measure_le_lem_52 {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) (hL : mass_2 L = 1) : 0 ≤ R := by
  by_contra hR
  have e := h.2 (-R) (by linarith)
  rw [h.1] at e
  exact one_ne_zero (hL.symm.trans (show mass_2 L = 0 by rw [mass_2, e, CoreArithmeticExtendNs4.val_bot]))
theorem ConvexMeasureExactNs.abs_le_lem_2132 {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) (hL : mass_2 L = 1) :
    norm_integral_eq_of_measurable_lem z ≤ R ∧ |z.integrable_integral_eq_of_tendsto_lem| ≤ R := by
  have hn := (abs_iff_lem_70.1 h).abs_le_lem_2132 (h.convex_measure_le_lem_52 hL) hL.le
  exact ⟨hn, (FilteredRingGrading.abs_le_lem_1098 hL z).trans hn⟩
theorem ConvexMeasureExactNs.smul {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) (c : ℝ≥0) : ConvexMeasureExactNs (c • z) (c * R) :=
  abs_iff_lem_70.2 ((abs_iff_lem_70.1 h).smul c)
theorem ConvexMeasureExactNs.convex_measure_eq_lem_126 {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) (c : ℝ) :
    ConvexMeasureExactNs (z.convex_measure_eq_lem_126 c) (R + |c|) := by
  refine ⟨?_, fun a ha => ?_⟩ <;> rw [FilteredRingGrading.convex_measure_eq_zero_lem_412]
  exacts [top_unique (h.1.symm.le.trans (z.anti (by linarith [neg_abs_le c]))),
    h.2 _ (by linarith [le_abs_self c])]
theorem ConvexMeasureExactNs.box {y z : FilteredRingGrading L} {R R' : ℝ} (h : ConvexMeasureExactNs y R) (h' : ConvexMeasureExactNs z R') :
    ConvexMeasureExactNs (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha => bot_unique ?_⟩
  · simpa [h.1, h'.1, neg_add_rev, add_comm] using FilteredRingGrading.convex_measure_le_lem_2472 y z (-R) (-R')
  refine (FilteredRingGrading.convex_measure_le_lem_646 (z := FilteredRingGrading.const (R + R')) (fun b c => ?_) a).trans
    (FilteredRingGrading.convex_measure_le_lem_886 ha).le
  rcases lt_or_ge R b with hb | hb
  · simp [h.2 b hb]
  rcases lt_or_ge R' c with hc | hc
  · simp [h'.2 c hc]
  simp [FilteredRingGrading.convex_measure_lt_lem_302 (by linarith : b + c ≤ R + R')]
theorem convex_measure_eq_lem_1712 (a : ℝ≥0) (z : FilteredRingGrading L) : ConvexMeasureExactNs (z.convex_measure_le_lem_8 a) a :=
  abs_iff_lem_70.2 (FilteredRingGrading.convex_measure_prop_lem_1338 z a)
theorem ConvexMeasureExactNs.convex_measure_le_lem_2782 {z : FilteredRingGrading L} {a : ℝ≥0} (h : ConvexMeasureExactNs z a) : z.convex_measure_le_lem_8 a = z :=
  (abs_iff_lem_70.1 h).convex_measure_le_lem_2782
theorem abs_le_lem_1176 (hL : mass_2 L = 1) (y : FilteredRingGrading L) {x : FilteredRingGrading L} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) :
    dist y.matrix_linear_eq_lem_3254 x ≤ dist y x ∧ |y.integrable_integral_eq_of_tendsto_lem| ≤ dist y x := by
  have hc : x.matrix_linear_eq_lem_3254 = x := by rw [FilteredRingGrading.matrix_linear_eq_lem_3254, hx, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
  have d := FilteredRingGrading.abs_le_lem_1176 hL y x
  have e := FilteredRingGrading.convex_measure_le_lem_2794 hL y x
  rw [hc] at d e; rw [hx, sub_zero] at e
  exact ⟨d, abs_le_of_sq_le_sq (by linarith [sq_nonneg (dist y.matrix_linear_eq_lem_3254 x)]) dist_nonneg⟩
private theorem abs_le_lem_914 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]; positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [abs_nonneg t, sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by gcongr; exact le_self_pow₀ h1 (by omega)
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul]; ring
theorem ConvexMeasureExactNs2.convex_measure_le_lem_1708 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} (h : ConvexMeasureExactNs2 x) {σ : ℝ} (hσ : norm_integral_eq_of_measurable_lem x ≤ σ)
    {a : ℝ≥0} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dist x (x.convex_measure_le_lem_8 a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  obtain ⟨hint, h_step_hyp_60696⟩ := h k
  rw [FilteredRingGrading.measurable_abs_integral_le_lem_2]
  calc _ ≤ ∫ t, (a : ℝ) ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.schemes_curves_eq_lem_2 :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hint.const_mul _)
          (.of_forall (abs_le_lem_914 ha hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * (((2 * k) ^ k : ℕ) * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        refine h_step_hyp_60696.trans (mul_le_mul ?_ (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 x) hσ _)
          (pow_nonneg (convex_measure_eq_zero_lem_728 x) _) (by positivity))
        exact_mod_cast abs_le_lem_246 k
    _ = _ := by push_cast; simp only [div_pow, mul_pow, ← pow_mul]; ring
private theorem exp_le_lem_518 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ)
    (h : 10 * √t * σ ≤ a) : (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hn : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hs
  have hr : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg σ), mul_nonneg (by linarith : 0 ≤ t - 2)
      (sq_nonneg σ), mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le (sq_nonneg a)]
  refine (pow_le_pow_left₀ (by positivity) hr _).trans ?_
  rw [← Real.exp_nat_mul, mul_neg_one, Real.exp_le_exp, neg_le_neg_iff]
  exact Nat.le_ceil t
theorem convex_measure_le_lem_368 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) (a : ℝ≥0),
    ConvexMeasureExactNs2 x → (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * norm_integral_eq_of_measurable_lem x ≤ a → dist x (x.convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [convex_measure_le_lem_2518, convex_measure_le_lem_3066 1 (4 * c)] with s hs matrix_eq_zero_lem_168
  obtain ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := hs
  intro L _ x a hx hac hxa
  have hp : 0 < s.lam ^ c := pow_pos (by linarith) c
  have hti : 0 ≤ s.convexMeasureDef_126 c := by rw [Sc.convexMeasureDef_126, inv_pow]; positivity
  rcases eq_or_ne a 0 with rfl | ha
  · rw [NNReal.coe_zero] at hxa
    obtain rfl : x = 0 := dist_eq_zero.1
      (by nlinarith [convex_measure_eq_zero_lem_728 x, Real.sqrt_pos.2 (by linarith : 0 < s.t)] : norm_integral_eq_of_measurable_lem x = 0)
    have hz : ConvexMeasureExactNs (0 : FilteredRingGrading L) ((0 : ℝ≥0) : ℝ) := ⟨by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168],
      fun b hb => by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, not_le.2 (by simpa using hb : (0 : ℝ) < b)]⟩
    rwa [hz.convex_measure_le_lem_2782, dist_self]
  have ha' : 0 < a := pos_iff_ne_zero.2 ha
  have hd := (ConvexMeasureExactNs2.convex_measure_le_lem_1708 hx le_rfl ha' (Nat.lt_ceil.2 (by simp; linarith))).trans
    (mul_le_mul_of_nonneg_left (exp_le_lem_518 ht ha' (convex_measure_eq_zero_lem_728 x) hxa) (sq_nonneg _))
  have h_lt_hyp_600 : 0 < s.J := by linarith
  rw [Sc.t, Real.exp_neg, Real.exp_log h_lt_hyp_600] at hd
  refine (sq_le_sq₀ dist_nonneg hti).1 (hd.trans ?_)
  rw [show s.lam ^ (4 * c) = (s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2 by ring] at matrix_eq_zero_lem_168
  calc _ ≤ (s.lam ^ c) ^ 2 * ((s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ a.2 hac 2) (inv_anti₀ (by positivity) (by linarith))
          (inv_nonneg.2 h_lt_hyp_600.le) (sq_nonneg _)
    _ = s.convexMeasureDef_126 c ^ 2 := by
        rw [Sc.convexMeasureDef_126, inv_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), one_mul,
          inv_pow]

end Exact

section Model
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}

theorem convex_measure_eq_lem_3174 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : ConvexMeasureExactNs2 (W.F x) := by
  have hn := (W.convex_measure_eq_zero_lem_364 h).2
  have hm : AEMeasurable (fun z : ℝ => x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    (measurable_const_mul _).aemeasurable
  have h_step_hyp_28838 : (W.F x).schemes_curves_eq_lem_2 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z :=
    FilteredRingGrading.convex_measure_eq_lem_4284 _ fun b => by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.convex_measure_eq_lem_6322 h b).symm
  intro k
  rw [h_step_hyp_28838, hn]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (integrable_eq_lem_248 (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]; rw [integral_const_mul, integral_eq_lem_214, mul_comm]
theorem convex_measure_eq_lem_3806 (I : Finset CombinatoricsGraphNs16) : (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I).CombinatoricsGraphNs34 := ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩
theorem convex_measure_eq_lem_3354 {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) : ConvexMeasureExactNs2 (IsMvpolyPolyIdealEqZeroPred12 W Z) := convex_measure_eq_lem_3174 (convex_measure_eq_lem_3392 h)
theorem convex_measure_eq_lem_1878 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureExactNs2 (convexMeasureDef_424 W I) ∧ norm_integral_eq_of_measurable_lem (convexMeasureDef_424 W I) ^ 2 = H (IsPrimeLePred116 I) := by
  refine ⟨convex_measure_eq_lem_3174 (convex_measure_eq_lem_3806 I), ?_⟩
  have hl : Loc (IsPrimeLePred116 I) := ⟨I, by intro ω ω' hω; exact funext fun n => hω n n.2⟩
  rw [← convex_measure_eq_lem_5852 (W := W) hl, IsMvpolyPolyIdealEqZeroPred12, convex_measure_iff_lem_304]
  exact congrArg (· ^ 2) (convex_measure_eq_lem_916 (W.convex_measure_eq_lem_4324 I)).1
theorem convex_measure_eq_lem_6926 (g : convexMeasureDef_312) (a : ℝ≥0) (u : W.M.F) : g • u.convex_measure_le_lem_8 a = (g • u).convex_measure_le_lem_8 a :=
  ConvexMeasureNs826.convex_measure_eq_lem_4680 (W.act.hom g) (W.prop_fld_1460 g Unit) a u
theorem ConvexMeasureExactNs.absDef_484 {Γ : Type} (Z : towerBound → Γ) {u : W.M.F} {R : ℝ} (h : ConvexMeasureExactNs u R) :
    ConvexMeasureExactNs (absDef_484 Z u) R := by
  have hc : CoreArithmeticNs176.ConvexMeasureNs650 {y : W.M.F | ConvexMeasureConeNs2 Z y} := (closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2
  lift R to ℝ≥0 using h.convex_measure_le_lem_52 W.mass
  have hp : ConvexMeasureConeNs2 Z (MatrixLinearNs370.absDef_484 Z u) := CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 hc u
  have hmem : (MatrixLinearNs370.absDef_484 Z u).convex_measure_le_lem_8 R ∈ {y : W.M.F | ConvexMeasureConeNs2 Z y} := fun g hg => by
    rw [convex_measure_eq_lem_6926, hp g hg]
  have hd : dist u ((MatrixLinearNs370.absDef_484 Z u).convex_measure_le_lem_8 R) ≤ dist u (MatrixLinearNs370.absDef_484 Z u) := by
    have := (FilteredRingGrading.abs_integral_eq_lem_10 R).dist_le_mul u (MatrixLinearNs370.absDef_484 Z u)
    rwa [h.convex_measure_le_lem_2782, NNReal.coe_one, one_mul] at this
  have heq : (MatrixLinearNs370.absDef_484 Z u).convex_measure_le_lem_8 R = MatrixLinearNs370.absDef_484 Z u := CoreArithmeticNs176.convex_measure_eq_lem_334 hc hmem hd
  rw [← heq]; exact convex_measure_eq_lem_1712 R _
theorem convex_measure_prop_lem_1216 {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] (f : L →o L')
    (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) {u : FilteredRingGrading L} {δ R : ℝ} :
    (ConvexMeasureExactNs u R → ConvexMeasureExactNs (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht u) R) ∧
      (IsConvexMeasureEqPred84 u δ R → IsConvexMeasureEqPred84 (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht u) δ R) := by
  have r : ConvexMeasureExactNs u R → ConvexMeasureExactNs (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht u) R := fun h =>
    ⟨by rw [FilteredRingGrading.convex_measure_eq_lem_466, h.1, ht], fun a ha => by
      rw [FilteredRingGrading.convex_measure_eq_lem_466, h.2 a ha]
      exact CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [core_arithmetic_eq_lem_15176, CoreArithmeticExtendNs4.val_bot])⟩
  exact ⟨r, fun h => ⟨fun a => congrArg f (h.1 a), r h.2⟩⟩
theorem convex_measure_prop_lem_1528 (g : convexMeasureDef_312) {u : W.M.F} {δ R : ℝ} :
    (ConvexMeasureExactNs u R → ConvexMeasureExactNs (g • u) R) ∧ (IsConvexMeasureEqPred84 u δ R → IsConvexMeasureEqPred84 (g • u) δ R) :=
  convex_measure_prop_lem_1216 _ (W.prop_fld_1460 g Unit) ((W.act.hom g).app Unit).map_top'

end Model

end PlacedTensorLiouville.MatrixLinearNs370
