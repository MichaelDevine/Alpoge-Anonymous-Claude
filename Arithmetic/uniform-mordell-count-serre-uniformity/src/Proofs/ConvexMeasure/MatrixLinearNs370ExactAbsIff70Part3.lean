module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart13
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExact
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart24
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780
import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpEqIntegrable

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

section Exact
variable {L : Type*} [CoreArithmeticExtendNs4 L]
private theorem abs_iff_lem_70 {z : FilteredRingGrading L} {R : ℝ} : ConvexMeasureExactNs z R ↔ z.ConvexMeasureNs78 R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem ConvexMeasureExactNs.mono {z : FilteredRingGrading L} {R R' : ℝ} (h : ConvexMeasureExactNs z R) (hR : R ≤ R') : ConvexMeasureExactNs z R' :=
  abs_iff_lem_70.2 ((abs_iff_lem_70.1 h).mono hR)
theorem ConvexMeasureExactNs.convex_measure_le_lem_52 {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) (hL : mass_2 L = 1) : 0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [CoreArithmeticExtendNs4.val_bot, ← mass_2, hL] at e
  exact one_ne_zero e
theorem ConvexMeasureExactNs.abs_le_lem_2132 {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) (hL : mass_2 L = 1) : norm_integral_eq_of_measurable_lem z ≤ R ∧ |z.integrable_integral_eq_of_tendsto_lem| ≤ R :=
  have le := (abs_iff_lem_70.1 h).abs_le_lem_2132 (h.convex_measure_le_lem_52 hL) hL.le
  ⟨le, (FilteredRingGrading.abs_le_lem_1098 hL z).trans le⟩
theorem ConvexMeasureExactNs.smul {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) (c : ℝ≥0) : ConvexMeasureExactNs (c • z) (c * R) :=
  abs_iff_lem_70.2 ((abs_iff_lem_70.1 h).smul c)
theorem ConvexMeasureExactNs.convex_measure_eq_lem_126 {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) (c : ℝ) : ConvexMeasureExactNs (z.convex_measure_eq_lem_126 c) (R + |c|) :=
  ⟨(abs_iff_lem_70.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
theorem ConvexMeasureExactNs.box {y z : FilteredRingGrading L} {R R' : ℝ} (h : ConvexMeasureExactNs y R) (h' : ConvexMeasureExactNs z R') :
    ConvexMeasureExactNs (y ⊞₂ z) (R + R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := FilteredRingGrading.convex_measure_le_lem_2472 y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
theorem convex_measure_eq_lem_1712 (a : ℝ≥0) (z : FilteredRingGrading L) : ConvexMeasureExactNs (z.convex_measure_le_lem_8 a) a := abs_iff_lem_70.2 (z.convex_measure_prop_lem_1338 a)
theorem ConvexMeasureExactNs.convex_measure_le_lem_2782 {z : FilteredRingGrading L} {a : ℝ≥0} (h : ConvexMeasureExactNs z a) : z.convex_measure_le_lem_8 a = z := (abs_iff_lem_70.1 h).convex_measure_le_lem_2782
theorem abs_le_lem_1176 (hL : mass_2 L = 1) (y : FilteredRingGrading L) {x : FilteredRingGrading L} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) :
    dist y.matrix_linear_eq_lem_3254 x ≤ dist y x ∧ |y.integrable_integral_eq_of_tendsto_lem| ≤ dist y x := by
  have e : x.matrix_linear_eq_lem_3254 = x := by rw [FilteredRingGrading.matrix_linear_eq_lem_3254, hx, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
  exact ⟨by simpa only [e] using FilteredRingGrading.abs_le_lem_1176 hL y x, by simpa only [hx, sub_zero] using FilteredRingGrading.abs_le_lem_2170 hL y x⟩

private theorem abs_le_lem_914 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
theorem ConvexMeasureExactNs2.convex_measure_le_lem_1708 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} (h : ConvexMeasureExactNs2 x) {σ : ℝ} (hσ : norm_integral_eq_of_measurable_lem x ≤ σ) {a : ℝ≥0} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) : dist x (x.convex_measure_le_lem_8 a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  have ha' : (0 : ℝ) < a := ha
  have fact : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * k) ^ k := by exact_mod_cast abs_le_lem_246 k
  have := convex_measure_eq_zero_lem_728 x
  calc dist x (x.convex_measure_le_lem_8 a) ^ 2 = ∫ t, max (|t| - a) 0 ^ 2 ∂x.schemes_curves_eq_lem_2 := FilteredRingGrading.measurable_abs_integral_le_lem_2 a x
    _ ≤ ∫ t, a ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.schemes_curves_eq_lem_2 :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (abs_le_lem_914 ha' hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * ((2 * k) ^ k * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2 * k : ℝ), ← pow_mul, ← pow_mul]; ring
private theorem exp_le_lem_518 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem convex_measure_le_lem_368 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) (a : ℝ≥0), ConvexMeasureExactNs2 x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * norm_integral_eq_of_measurable_lem x ≤ a → dist x (x.convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [convex_measure_le_lem_2518, convex_measure_le_lem_3066 1 (4 * c), convex_measure_lt_lem_288] with s ⟨ht, hl, matrix_eq_zero_lem_168⟩ h_mem_hyp_1720 ⟨_, _, convexMeasureDef_126, _⟩ L _ x a hx ha hσ
  have h_ne_zero_hyp_608 : 0 < s.lam := by linarith
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := convex_measure_iff_lem_82.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (convex_measure_eq_zero_lem_728 x))
    have range : ConvexMeasureExactNs x (0 : ℝ≥0) := zero ▸ ⟨FilteredRingGrading.convex_measure_lt_lem_302 (by simp), fun _ => FilteredRingGrading.convex_measure_le_lem_886⟩
    rw [range.convex_measure_le_lem_2782, dist_self]
    exact (convexMeasureDef_126 c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (convexMeasureDef_126 c).le two_ne_zero).1 ?_
  calc dist x (x.convex_measure_le_lem_8 a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * norm_integral_eq_of_measurable_lem x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.convex_measure_le_lem_1708 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact exp_le_lem_518 ht pos (convex_measure_eq_zero_lem_728 x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log h_lt_hyp_1466]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using h_mem_hyp_1720
    _ = s.convexMeasureDef_126 c ^ 2 := by rw [Sc.convexMeasureDef_126, inv_pow]; field
end Exact

section Model
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}
theorem convex_measure_eq_lem_3174 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : ConvexMeasureExactNs2 (W.F x) := fun k => by
  have law : (W.F x).schemes_curves_eq_lem_2 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
    refine FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => ?_
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, W.convex_measure_eq_lem_6322 h, IsAbsLePred54, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.convex_measure_eq_zero_lem_364 h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_eq_lem_214]
  exact ⟨(integrable_eq_lem_248 _).const_mul _, (mul_comm _ _).le⟩
theorem convex_measure_eq_lem_3806 (I : Finset CombinatoricsGraphNs16) : (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I).CombinatoricsGraphNs34 := ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩
end Model
theorem convex_measure_eq_lem_3354 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) : ConvexMeasureExactNs2 (IsMvpolyPolyIdealEqZeroPred12 W Z) :=
  convex_measure_eq_lem_3174 (convex_measure_eq_lem_3392 h)
theorem convex_measure_eq_lem_1878 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (I : Finset CombinatoricsGraphNs16) :
    ConvexMeasureExactNs2 (convexMeasureDef_424 W I) ∧ norm_integral_eq_of_measurable_lem (convexMeasureDef_424 W I) ^ 2 = H (IsPrimeLePred116 I) :=
  ⟨convex_measure_eq_lem_3174 (convex_measure_eq_lem_3806 I), by rw [(convex_measure_eq_lem_916 (disjoint_eq_lem_36 (W := W) I)).1, convex_measure_eq_lem_5852 (discr_measurable_eq_lem I).1]⟩
theorem convex_measure_eq_lem_6926 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (g : convexMeasureDef_312) (a : ℝ≥0) (u : W.M.F) :
    g • u.convex_measure_le_lem_8 a = (g • u).convex_measure_le_lem_8 a := FilteredRingGrading.convex_measure_eq_lem_3446 _ (W.prop_fld_1460 g Unit) (W.act.hom g).matrix_linear_eq_lem_13016 a u
theorem ConvexMeasureExactNs.absDef_484 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} (Z : towerBound → Γ) {u : W.M.F} {R : ℝ}
    (h : ConvexMeasureExactNs u R) : ConvexMeasureExactNs (absDef_484 Z u) R := by
  lift R to ℝ≥0 using h.convex_measure_le_lem_52 W.mass
  have cc := (closed_abs_eq_lem_2 (X := W.M.F) Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2
  have fix : ConvexMeasureConeNs2 Z ((MatrixLinearNs370.absDef_484 Z u).convex_measure_le_lem_8 R) := fun g hg =>
    (convex_measure_eq_lem_6926 g R _).trans (congrArg _ (CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 cc u g hg))
  have sum_ne_zero_of_abs_lem := (FilteredRingGrading.abs_integral_eq_lem_10 R).dist_le_mul u (MatrixLinearNs370.absDef_484 Z u)
  rw [h.convex_measure_le_lem_2782, NNReal.coe_one, one_mul] at sum_ne_zero_of_abs_lem
  rw [MatrixLinearNs370.absDef_484, ← CoreArithmeticNs176.convex_measure_eq_lem_334 cc fix sum_ne_zero_of_abs_lem]
  exact convex_measure_eq_lem_1712 R _
theorem convex_measure_prop_lem_1216 {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    {u : FilteredRingGrading L} {δ R : ℝ} : (ConvexMeasureExactNs u R → ConvexMeasureExactNs (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht u) R) ∧
      (IsConvexMeasureEqPred84 u δ R → IsConvexMeasureEqPred84 (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht u) δ R) :=
  have range : ConvexMeasureExactNs u R → ConvexMeasureExactNs (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (FilteredRingGrading.convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
theorem convex_measure_prop_lem_1528 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (g : convexMeasureDef_312) {u : W.M.F} {δ R : ℝ} :
    (ConvexMeasureExactNs u R → ConvexMeasureExactNs (g • u) R) ∧ (IsConvexMeasureEqPred84 u δ R → IsConvexMeasureEqPred84 (g • u) δ R) :=
  convex_measure_prop_lem_1216 _ (W.prop_fld_1460 g Unit) (W.act.hom g).matrix_linear_eq_lem_13016

end PlacedTensorLiouville.MatrixLinearNs370
