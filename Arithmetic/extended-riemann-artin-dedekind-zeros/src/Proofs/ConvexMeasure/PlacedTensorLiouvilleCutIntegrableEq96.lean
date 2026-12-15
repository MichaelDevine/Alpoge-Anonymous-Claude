module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureCutPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart59

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2080
open CoreArithmeticNs3666 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {P : Sublattice L} {d : L → ℝ}

private theorem integrable_eq_lem_96 {s : ℝ → L} (h : Antitone s) : Antitone fun t => val (s t) :=
  fun _ _ e => ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (h e)

theorem integral_le_lem_76 {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have key : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      V (a + n * t) - V a ≤ (∫ b in a..(a + n * t), r b) + t * (r a - r (a + n * t)) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      have e : a + ((n + 1 : ℕ) : ℝ) * t = a + n * t + t := by push_cast; ring
      rw [e, ← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable
        anti.intervalIntegrable]
      have h1 := h (a + n * t) (a + n * t + t) (by linarith)
      have h2 := (integral_le_lem_96 anti (show a + n * t ≤ a + n * t + t by linarith)).1
      rw [add_sub_cancel_left] at h1 h2
      linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) * (r a - r c) / ε)
  have core_arithmetic_lt_lem_222 : (0 : ℝ) < n + 1 := by positivity
  have k := key (n + 1) (div_nonneg (sub_nonneg.2 hac) core_arithmetic_lt_lem_222.le)
  rw [Nat.cast_succ, mul_div_cancel₀ _ core_arithmetic_lt_lem_222.ne', add_sub_cancel] at k
  rw [div_lt_iff₀ hε] at hn
  have small : (c - a) / (n + 1) * (r a - r c) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ core_arithmetic_lt_lem_222]
    nlinarith
  linarith

theorem integral_eq_lem_46 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, ConvexMeasureNs1010 P d a (s a)) {a c : ℝ}
    (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have k := integral_eq_lem_318 (V := fun b => -(d (s b) - b * val (s b)))
    (integrable_eq_lem_96 anti) h
    (fun x y _ hxy => by
      have m1 := (max x).2 (s y) (max y).1
      have log_sum_prod_exists_lem := (max y).2 (s x) (max x).1
      constructor <;> linarith)
  linarith

theorem convex_measure_eq_zero_lem_340 (x : FilteredRingGrading L) (a : ℝ) : ConvexMeasureNs1010 ⊤ (fun S => tensorLiouvilleDef_126 (propIndicator S) x) a (x.step a) :=
  ⟨by simp, fun T _ => (convex_measure_le_lem_1700 x a T).1⟩

theorem convex_measure_eq_zero_lem_618 (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator ⊥) x = 0 := by
  rw [convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]

private theorem sqrt_integral_le_lem_2 (S : L) : norm_integral_eq_of_measurable_lem (propIndicator S) = √(val S) := by
  rw [← integral_eq_lem_300 S, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]

private theorem integral_eq_lem_326 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t, a < t → t ≤ b → f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
    rw [uIoc_of_le hab] at ht; exact h t ht.1 ht.2)

private theorem convex_measure_le_lem_1300 (x : FilteredRingGrading L) (S : L) : Antitone fun t => val (S ⊓ x.step t) :=
  integrable_eq_lem_96 fun _ _ h => inf_le_inf_left _ (x.anti h)

private theorem integral_le_lem_8 {v : ℝ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) : Antitone fun t : ℝ => if t ≤ 0 then v else 0 := by
  intro a b hab
  dsimp only
  split_ifs <;> linarith

private theorem integral_le_lem_88 {v : ℝ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) {n : ℝ} (hn : 0 ≤ n) :
    ∫ t in (-n)..n, (if t ≤ 0 then v else 0) = n * v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (integral_le_lem_8 core_arithmetic_eq_lem_15176).intervalIntegrable (integral_le_lem_8 core_arithmetic_eq_lem_15176).intervalIntegrable,
    integral_eq_lem_326 (g := fun _ => v) (by linarith) fun t _ h => by simp [h],
    integral_eq_lem_326 (g := fun _ => 0) hn fun t h _ => by simp [h]]
  simp

theorem convex_measure_le_lem_2046 (S : L) (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator S) x ≤ norm_integral_eq_of_measurable_lem x * √(val S) :=
  (le_abs_self _).trans ((abs_le_lem_606 _ _).trans (by rw [sqrt_integral_le_lem_2, mul_comm]))

theorem measurable_exp_eq_lem {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ}
    (hR : 0 ≤ R) :
    ConvexMeasureRingNs fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  have lo : ∀ a ≤ -R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊤ : L) :=
    fun a ha => ite_eq_left ha
  have hi : ∀ a > R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊥ : L) := fun a ha =>
    (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))
  have mid : ∀ a, -R < a → a ≤ R → (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = s a :=
    fun a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have matrix_linear_eq_lem_6810 : Antitone fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else (⊥ : L) := by
    intro a b hab
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact anti hab | (exfalso; linarith)
  refine ⟨matrix_linear_eq_lem_6810, fun a => ?_, ?_, ?_, (integrable_eq_lem_4 matrix_linear_eq_lem_6810 lo hi).1,
    (integrable_eq_lem_4 matrix_linear_eq_lem_6810 lo hi).2⟩
  · refine le_antisymm (le_iInf₂ fun b hb => matrix_linear_eq_lem_6810 (le_of_lt hb)) ?_
    rcases le_or_gt a (-R) with ha | ha
    · rw [lo a ha]; exact le_top
    rcases le_or_gt a R with ha' | ha'
    · rw [mid a ha ha', left a]
      refine le_iInf₂ fun b hb => ?_
      have hc : b ⊔ (a - R) / 2 < a := sup_lt_iff.2 ⟨hb, by linarith⟩
      refine iInf₂_le_of_le _ hc ?_
      rw [mid _ (lt_of_lt_of_le (by linarith) le_sup_right) (by linarith)]
      exact anti le_sup_left
    · exact iInf₂_le_of_le ((R + a) / 2) (by simp only [mem_Iio]; linarith)
        (by rw [hi _ (by linarith), hi a ha'])
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (by rw [lo _ le_rfl]))
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (by rw [hi _ (by linarith)]))

section Cut
variable {s : ℝ → L} (hd : ConvexMeasureCutNs P d) (anti : Antitone s) (max : ∀ a, ConvexMeasureNs1010 P d a (s a)) {R : ℝ}
  {x : FilteredRingGrading L} (hx : ConvexMeasureNs78 x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem convex_measure_le_lem_260 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    tensorLiouvilleDef_126 (propIndicator (s a)) x ≤ d (s a) ∧ tensorLiouvilleDef_126 (propIndicator (s a)) x - tensorLiouvilleDef_126 (propIndicator ⊤) x ≤ d (s a) - d ⊤ := by
  have hR : 0 ≤ R := by linarith
  have F : ∀ S, tensorLiouvilleDef_126 (propIndicator S) x = -R * val S + ∫ b in (-R)..R, val (x.step b ⊓ S) := fun S => by
    rw [convex_measure_eq_lem_500, integral_eq_lem_346 hR (hx.low _ le_rfl) hx.high, convex_measure_eq_lem_3758]
    simp only [convex_measure_eq_lem_1918]
  have ii : ∀ (S : L) (u v : ℝ), IntervalIntegrable (fun b => val (x.step b ⊓ S)) volume u v :=
    fun S u v => (integrable_eq_lem_96 fun b c hbc => inf_le_inf_right _ (x.anti hbc)).intervalIntegrable
  have S1 := integral_eq_lem_46 anti max h₂
  have CoreArithmeticNs2740 := integral_eq_lem_46 anti max (show -R ≤ R by linarith)
  have linear_recurrence_eq_lem_476 := (max R).2 ⊥ hd.bot_mem
  rw [hd.bot, CoreArithmeticExtendNs4.val_bot] at linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_486 := (max (-R)).2 ⊤ hd.top_mem
  have CoreArithmeticNs1898 := F (s a)
  have CombinatoricsGraphNs938 := F ⊤
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ a) (ii _ a _),
    integral_eq_lem_326 h₁.le (g := fun _ => val (s a)) fun b h1 h2 => by
      rw [mid b h1 (h2.trans h₂), inf_eq_right.2 (anti h2)],
    integral_eq_lem_326 h₂ (g := fun b => val (s b)) fun b h1 h2 => by
      rw [mid b (h₁.trans h1) h2, inf_eq_left.2 (anti h1.le)],
    intervalIntegral.integral_const, smul_eq_mul] at CoreArithmeticNs1898
  rw [integral_eq_lem_326 (by linarith) (g := fun b => val (s b)) fun b h1 h2 => by
    rw [inf_top_eq, mid b h1 h2]] at CombinatoricsGraphNs938
  constructor <;> linarith

theorem abs_le_lem_1970 (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : FilteredRingGrading L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_30 d y ≤ B * norm_integral_eq_of_measurable_lem y) :
    norm_integral_eq_of_measurable_lem x ≤ |B| := by
  have coreArithmeticDef_2612 : ∀ c, x.step c ∈ P := fun c => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; exact hd.top_mem
    rcases le_or_gt c R with h2 | h2
    · rw [mid c h1 h2]; exact (max c).1
    · rw [hx.high c h2]; exact hd.bot_mem
  have PolynomialRingsNs244 : ∀ c, -R < c → tensorLiouvilleDef_126 (propIndicator (x.step c)) x ≤ d (x.step c) := fun c hc => by
    rcases le_or_gt c R with h2 | h2
    · rw [mid c hc h2]; exact (convex_measure_le_lem_260 hd anti max hx mid hc h2).1
    · rw [hx.high c h2, convex_measure_eq_zero_lem_618, hd.bot]
  have BinaryPolynomial : ∀ c ≤ R, tensorLiouvilleDef_126 (propIndicator (x.step c)) x - tensorLiouvilleDef_126 (propIndicator ⊤) x ≤ d (x.step c) - d ⊤ := fun c hc => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; simp
    · rw [mid c h1 hc]; exact (convex_measure_le_lem_260 hd anti max hx mid h1 hc).2
  have bound : ∀ δ : ℝ, 0 < δ → δ ≤ R →
      norm_integral_eq_of_measurable_lem x ^ 2 ≤ |B| * norm_integral_eq_of_measurable_lem x + (|B| + norm_integral_eq_of_measurable_lem x) * √(2 * (R + δ) * (δ * mass_2 L)) := by
    intro δ hδ h_le_hyp_14022
    have fin := hx.convex_measure_finite_lem_6 hδ
    have h_step_hyp_55224 : ∀ a, (x.convex_measure_prop_lem δ 0 hδ).step a = x.step (δ * ⌈a / δ⌉) := fun a => by simp
    have cont_eq_lem_314 : ∀ a, a ≤ δ * ⌈a / δ⌉ := fun a => (div_le_iff₀' hδ).1 (Int.le_ceil _)
    have h_step_hyp_9140 : ∀ a, δ * ⌈a / δ⌉ < a + δ := fun a => by
      nlinarith [Int.ceil_lt_add_one (a / δ), mul_div_cancel₀ a hδ.ne']
    have artin_galois_eq_lem_6348 : tensorLiouvilleDef_126 x (x.convex_measure_prop_lem δ 0 hδ) ≤ B * norm_integral_eq_of_measurable_lem (x.convex_measure_prop_lem δ 0 hδ) := by
      rw [convex_measure_eq_lem_500, convex_measure_lt_lem_368]
      refine (convex_measure_le_lem_1812 (convex_measure_eq_zero_lem_618 x) hd.bot fin (fun a ha => ?_) (fun a ha => ?_)).trans
        (hB _ fin fun a => by rw [h_step_hyp_55224]; exact coreArithmeticDef_2612 _)
      · simp only [h_step_hyp_55224]; exact PolynomialRingsNs244 _ (by linarith [cont_eq_lem_314 a])
      · simp only [h_step_hyp_55224]; exact BinaryPolynomial _ (by linarith [h_step_hyp_9140 a])
    have h_coeff_eq_hyp_48 : ∀ a, (x.convex_measure_eq_lem_126 (-δ)).step a ≤ (x.convex_measure_prop_lem δ 0 hδ).step a := fun a => by
      rw [convex_measure_eq_zero_lem_412, h_step_hyp_55224]; exact x.anti (by linarith [h_step_hyp_9140 a])
    have complex_analytic_prop_of_matrix_zmod_lem_2 : x.integrable_integral_eq_of_tendsto_lem - (x.convex_measure_prop_lem δ 0 hδ).integrable_integral_eq_of_tendsto_lem ≤ δ * mass_2 L := by
      have k := integrable_le_lem_14 h_coeff_eq_hyp_48
      rw [convex_measure_eq_zero_lem_802] at k
      linarith
    have h_abs_integral_hyp : ∫ p, |p.1 - p.2| ∂complex_analytic_eq_lem_698 (x.convex_measure_prop_lem δ 0 hδ) x = x.integrable_integral_eq_of_tendsto_lem - (x.convex_measure_prop_lem δ 0 hδ).integrable_integral_eq_of_tendsto_lem := by
      rw [integrable_integral_eq_lem_28 (x.convex_measure_prop_lem δ 0 hδ) x, integral_eq_lem_418 (x.convex_measure_prop_lem δ 0 hδ) x,
        ← integral_sub (integrable_eq_lem_126 _ _) (integrable_eq_lem_210 _ _)]
      exact integral_congr_ae ((convex_measure_le_lem_1350 (convex_measure_le_lem_1326 x hδ)).mono fun p hp =>
        (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _))
    have finrankSubmoduleLogDef : dist (x.convex_measure_prop_lem δ 0 hδ) x ^ 2 ≤ 2 * (R + δ) * (δ * mass_2 L) := by
      have k := (abs_integral_le_lem_4 (hx.convex_measure_prop_lem hδ) (hx.mono (by linarith : R ≤ R + δ))).1
      rw [h_abs_integral_hyp] at k
      exact k.trans (mul_le_mul_of_nonneg_left complex_analytic_prop_of_matrix_zmod_lem_2 (by linarith))
    have det_norm_le_of_matrix_card_lem : dist x (x.convex_measure_prop_lem δ 0 hδ) ≤ √(2 * (R + δ) * (δ * mass_2 L)) := by
      rw [dist_comm]; exact (le_abs_self _).trans (Real.abs_le_sqrt finrankSubmoduleLogDef)
    have core_arithmetic_le_lem_4728 := convex_measure_le_lem_66 x x (x.convex_measure_prop_lem δ 0 hδ)
    rw [convex_measure_eq_zero_lem_266] at core_arithmetic_le_lem_4728
    have ny : norm_integral_eq_of_measurable_lem (x.convex_measure_prop_lem δ 0 hδ) ≤ norm_integral_eq_of_measurable_lem x + dist x (x.convex_measure_prop_lem δ 0 hδ) :=
      (dist_triangle_left _ 0 x).trans_eq (add_comm _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (convex_measure_eq_zero_lem_728 (x.convex_measure_prop_lem δ 0 hδ)),
      mul_le_mul_of_nonneg_left ny (abs_nonneg B), mul_le_mul_of_nonneg_left det_norm_le_of_matrix_card_lem (convex_measure_eq_zero_lem_728 x),
      mul_le_mul_of_nonneg_left det_norm_le_of_matrix_card_lem (abs_nonneg B)]
  have main : norm_integral_eq_of_measurable_lem x ^ 2 ≤ |B| * norm_integral_eq_of_measurable_lem x := by
    have cont : Continuous fun δ : ℝ =>
        |B| * norm_integral_eq_of_measurable_lem x + (|B| + norm_integral_eq_of_measurable_lem x) * √(2 * (R + δ) * (δ * mass_2 L)) := by fun_prop
    have T := (cont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat R)
    simp only [add_zero, zero_mul, mul_zero, Real.sqrt_zero] at T
    refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun k hk => bound _ ?_ ?_⟩)
    · exact div_pos hR (by exact_mod_cast hk)
    · exact div_le_self hR.le (by exact_mod_cast hk)
  nlinarith [convex_measure_eq_zero_lem_728 x, abs_nonneg B]
end Cut

private theorem integral_le_of_cont_measurable_lem {C : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (mF : ∀ n, Measurable (F n))
    (mG : Measurable G) (MatrixLinearNs1222 : ∀ t > 0, 0 ≤ G t) (ev : ∀ t, ∀ᶠ n in atTop, F n t = G t)
    (hF : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (F n t) ≤ ENNReal.ofReal C) :
    IntegrableOn G (Ioi 0) := by
  refine And.intro mG.aestronglyMeasurable ((hasFiniteIntegral_iff_ofReal
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ MatrixLinearNs1222))).2 (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := C))))
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (G t)
      = ∫⁻ t in Ioi 0, liminf (fun n => ENNReal.ofReal (F n t)) atTop := lintegral_congr fun t => by
        rw [liminf_congr ((ev t).mono fun n h => congrArg ENNReal.ofReal h), liminf_const]
    _ ≤ _ := lintegral_liminf_le fun n => (mF n).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hF)

theorem integrable_eq_lem_110 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → FilteredRingGrading L}
    (hx : ∀ n, norm_integral_eq_of_measurable_lem (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (mass_2 L - val (s a))) (Iio 0) := by
  have ev : ∀ t, ∀ᶠ n : ℕ in atTop, (x n).step t = s t := fun t =>
    (eventually_ge_atTop ⌈|t|⌉₊).mono fun n hn => by
      have := (Nat.le_ceil |t|).trans (Nat.cast_le.2 hn)
      exact mid n t (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have sq : ∀ n, ENNReal.ofReal (norm_integral_eq_of_measurable_lem (x n) ^ 2) ≤ ENNReal.ofReal (C ^ 2) := fun n =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (hx n) 2)
  have core_arithmetic_eq_lem_15176 := integrable_eq_lem_96 anti
  refine ⟨integral_le_of_cont_measurable_lem (fun n => measurable_id.mul (integrable_eq_lem_96 (x n).anti).measurable)
    (measurable_id.mul core_arithmetic_eq_lem_15176.measurable)
    (fun t ht => mul_nonneg ht.le (convex_measure_le_lem_4022 _)) (fun t => (ev t).mono fun n h => by simp [h])
    fun n => (integral_le_lem_28 _).trans (sq n), ?_⟩
  have hn := integral_le_of_cont_measurable_lem (G := fun t => t * (mass_2 L - val (s (-t)))) (fun n => measurable_id.mul
    (measurable_const.sub ((integrable_eq_lem_96 (x n).anti).measurable.comp measurable_neg)))
    (measurable_id.mul (measurable_const.sub (core_arithmetic_eq_lem_15176.measurable.comp measurable_neg)))
    (fun t ht => mul_nonneg ht.le (sub_nonneg.2 (ConvexMeasureNs2062.core_arithmetic_le_lem_3852 le_top)))
    (fun t => (ev (-t)).mono fun n h => by simp [h]) fun n => (integral_le_lem_128 _).trans (sq n)
  rw [← integrable_indicator_iff measurableSet_Iio]
  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1
  ext a
  by_cases ha : a < 0 <;> simp [indicator_apply, ha]

private theorem tendsto_eq_lem_540 (S : L) (h : FilteredRingGrading L) : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..n,
    (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) atTop (𝓝 (tensorLiouvilleDef_126 (propIndicator S) h)) := by
  rw [integral_le_lem_134]
  exact intervalIntegral_tendsto_integral (integrable_le_lem_4 S h)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

section Max
variable (hd : ConvexMeasureCutNs P d) {h : FilteredRingGrading L} (max : ∀ a, ConvexMeasureNs1010 P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem convex_measure_le_lem_2168 {S : L} (hS : S ∈ P) : d S ≤ tensorLiouvilleDef_126 (propIndicator S) h := by
  have hu := convex_measure_le_lem_1300 h S
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.infClosed hS (max b).1
  have vS := convex_measure_le_lem_4022 S
  have comb : ∀ n : ℕ, d S ≤ (∫ t in (-(n : ℝ))..n,
      (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) + |B| * √(val (h.step n)) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have w := integral_le_lem_76
      (V := fun t => -(d (S ⊓ h.step t) - t * val (S ⊓ h.step t))) hu (by linarith : -(n : ℝ) ≤ n)
      fun b c hbc => by
        have matrix_linear_le_lem_2338 := hd.sup _ (mem b) _ (max c).1
        have IsMatrixLinearLePred76 := (max c).2 _ (P.supClosed (mem b) (max c).1)
        have e1 : S ⊓ h.step b ⊓ h.step c = S ⊓ h.step c := by
          rw [inf_assoc, inf_eq_right.2 (h.anti hbc)]
        have mvpolyPolyDef_182 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (S ⊓ h.step b) (h.step c)
        rw [e1] at matrix_linear_le_lem_2338 mvpolyPolyDef_182
        linear_combination matrix_linear_le_lem_2338 + IsMatrixLinearLePred76 + c * mvpolyPolyDef_182
    have matrix_linear_le_lem_2338 := hd.sup _ hS _ (max (-n)).1
    have IsMatrixLinearLePred76 := (max (-n)).2 _ (P.supClosed hS (max (-n)).1)
    have mvpolyPolyDef_182 := congrArg ((-(n : ℝ)) * ·) (ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S (h.step (-n)))
    have h1 := hB _ (mem n)
    have h2 : B * √(val (S ⊓ h.step n)) ≤ |B| * √(val (h.step n)) := by
      gcongr <;> first | exact le_abs_self B | exact ConvexMeasureNs2062.core_arithmetic_le_lem_3852 inf_le_right
    have h3 : 0 ≤ n * val (S ⊓ h.step n) := mul_nonneg hn (convex_measure_le_lem_4022 _)
    rw [intervalIntegral.integral_sub hu.intervalIntegrable (integral_le_lem_8 vS).intervalIntegrable,
      integral_le_lem_88 vS hn]
    linarith
  have T := (tendsto_eq_lem_540 S h).add
    (((Real.continuous_sqrt.tendsto 0).comp (tendsto_eq_lem_144 h)).const_mul |B|)
  rw [Real.sqrt_zero, mul_zero, add_zero] at T
  exact ge_of_tendsto T (Eventually.of_forall comb)

omit hB in
theorem convex_measure_le_lem_176 (a : ℝ) : tensorLiouvilleDef_126 (propIndicator (h.step a)) h ≤ d (h.step a) := by
  have vS := convex_measure_le_lem_4022 (h.step a)
  refine le_of_tendsto (tendsto_eq_lem_540 _ h) (eventually_atTop.2 ⟨⌈|a|⌉₊, fun n hn => ?_⟩)
  have hn' : |a| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : -(n : ℝ) ≤ a := by linarith [neg_abs_le a]
  have h2 : a ≤ n := by linarith [le_abs_self a]
  have ii := fun u v => (convex_measure_le_lem_1300 h (h.step a)).intervalIntegrable (μ := volume) (a := u) (b := v)
  rw [intervalIntegral.integral_sub (ii _ _) (integral_le_lem_8 vS).intervalIntegrable,
    integral_le_lem_88 vS (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (ii _ a)
    (ii a _)]
  have S1 := integral_eq_lem_46 h.anti max h2
  have linear_recurrence_eq_lem_476 := (max n).2 ⊥ hd.bot_mem
  rw [hd.bot, CoreArithmeticExtendNs4.val_bot] at linear_recurrence_eq_lem_476
  rw [integral_eq_lem_326 h1 (g := fun _ => val (h.step a)) fun t _ ht => by rw [inf_eq_left.2 (h.anti ht)],
    integral_eq_lem_326 h2 (g := fun t => val (h.step t)) fun t ht _ => by rw [inf_eq_right.2 (h.anti ht.le)],
    intervalIntegral.integral_const, smul_eq_mul]
  linarith
end Max

theorem convex_measure_le_lem_3524 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : FilteredRingGrading L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_30 d y ≤ B * norm_integral_eq_of_measurable_lem y)
    {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have k := hB (propIndicator S) (ConvexMeasureNs2080.convex_measure_eq_zero_lem_768 S) (fun a => by
    rw [convex_measure_le_lem_1502]
    split_ifs <;> assumption)
  rwa [ConvexMeasureNs2080.convex_measure_le_lem_1768 h0, sqrt_integral_le_lem_2] at k

theorem ConvexMeasureCutNs.core_arithmetic_eq_lem_13310 (hd : ConvexMeasureCutNs P d) {B : ℝ}
    (hB : ∀ y : FilteredRingGrading L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_30 d y ≤ B * norm_integral_eq_of_measurable_lem y) :
    ∃ h : FilteredRingGrading L, (∀ S ∈ P, d S ≤ tensorLiouvilleDef_126 (propIndicator S) h) ∧
      (∀ a, h.step a ∈ P ∧ d (h.step a) = tensorLiouvilleDef_126 (propIndicator (h.step a)) h) ∧ norm_integral_eq_of_measurable_lem h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.matrix_exists_of_card_lem
  have hB' : ∀ S ∈ P, d S ≤ B * √(val S) := fun S hS =>
    convex_measure_le_lem_3524 hd.bot hd.bot_mem hd.top_mem hB hS
  let wittSubspaceDef_1026 : ℕ → FilteredRingGrading L := fun n => FilteredRingGrading.convexMeasureDef_16 _ (measurable_exp_eq_lem anti left (R := (n : ℝ) + 1) (by positivity))
  have mvpolyPolyDef_574 : ∀ n : ℕ, ConvexMeasureNs78 (wittSubspaceDef_1026 n) ((n : ℝ) + 1) := fun n =>
    ⟨fun a ha => ite_eq_left ha,
      fun a ha => (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))⟩
  have cm : ∀ (n : ℕ) a, -((n : ℝ) + 1) < a → a ≤ (n : ℝ) + 1 → (wittSubspaceDef_1026 n).step a = s a :=
    fun n a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have cn : ∀ n, norm_integral_eq_of_measurable_lem (wittSubspaceDef_1026 n) ≤ |B| := fun n =>
    abs_le_lem_1970 hd anti max (mvpolyPolyDef_574 n) (cm n) (by positivity) hB
  have sq := integrable_eq_lem_110 anti cn cm
  let h : FilteredRingGrading L := ⟨s, anti, left, top, bot, sq.1, sq.2⟩
  refine ⟨h, fun S hS => convex_measure_le_lem_2168 hd max hB' hS, fun a => ⟨(max a).1,
    le_antisymm (convex_measure_le_lem_2168 hd max hB' (max a).1) (convex_measure_le_lem_176 hd max a)⟩, ?_⟩
  have h_step_hyp_59568 : ∀ (n : ℕ) a, -((n : ℝ≥0) : ℝ) < a → a ≤ ((n : ℝ≥0) : ℝ) →
      (h.convex_measure_le_lem_8 n).step a = s a := fun n a h1 h2 => by
    rw [convex_measure_le_lem_2954]
    simp only [not_le.2 h1, h2, ↓reduceIte]
    try rfl
  have T := (tendsto_abs_integral_eq_lem_2 h).const_add |B|
  rw [add_zero] at T
  refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have IsCoreArithmeticLtPred24 : dist (h.convex_measure_le_lem_8 n) 0 ≤ |B| := abs_le_lem_1970 hd anti max (convex_measure_prop_lem_1338 h n) (h_step_hyp_59568 n)
    (by exact_mod_cast (show 0 < n by omega)) hB
  have t := dist_triangle h (h.convex_measure_le_lem_8 n) 0
  show dist h 0 ≤ _
  linarith

end ConvexMeasureNs2080
end PlacedTensorLiouville
