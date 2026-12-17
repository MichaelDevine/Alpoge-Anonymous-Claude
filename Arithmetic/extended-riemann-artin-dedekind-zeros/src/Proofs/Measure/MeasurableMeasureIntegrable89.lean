module

public import Proofs.Measure.MeasureDerivTendstoDefs2
public import Proofs.Measure.MeasurableMeasureIntegrableLe44
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasurableMeasureIntegrableLe64
public import Proofs.Convex.ConvexMeasureIntegralLe2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6445
open aux_sym_10020 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {P : Sublattice L} {d : L → ℝ}

private theorem aux_lem_14652 {s : ℝ → L} (h : Antitone s) : Antitone fun t => val (s t) :=
  fun _ _ e => AuxStruct315.aux_le_lem_5883 (h e)

theorem integral_le_lem_27 {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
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
      have h2 := (integral_le_lem_34 anti (show a + n * t ≤ a + n * t + t by linarith)).1
      rw [add_sub_cancel_left] at h1 h2
      linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) * (r a - r c) / ε)
  have aux_sym_3122 : (0 : ℝ) < n + 1 := by positivity
  have k := key (n + 1) (div_nonneg (sub_nonneg.2 hac) aux_sym_3122.le)
  rw [Nat.cast_succ, mul_div_cancel₀ _ aux_sym_3122.ne', add_sub_cancel] at k
  rw [div_lt_iff₀ hε] at hn
  have small : (c - a) / (n + 1) * (r a - r c) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ aux_sym_3122]
    nlinarith
  linarith

theorem integral_eq_lem_13 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, AuxNs3272 P d a (s a)) {a c : ℝ}
    (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have k := integral_eq_lem_77 (V := fun b => -(d (s b) - b * val (s b)))
    (aux_lem_14652 anti) h
    (fun x y _ hxy => by
      have m1 := (max x).2 (s y) (max y).1
      have aux_sym_1112 := (max y).2 (s x) (max x).1
      constructor <;> linarith)
  linarith

theorem aux_lem_9702 (x : aux_sym_6440 L) (a : ℝ) : AuxNs3272 ⊤ (fun S => aux_sym_6129 (aux_sym_294 S) x) a (x.step a) :=
  ⟨by simp, fun T _ => (aux_le_lem_4153 x a T).1⟩

theorem aux_eq_zero_lem_1174 (x : aux_sym_6440 L) : aux_sym_6129 (aux_sym_294 ⊥) x = 0 := by
  rw [aux_eq_zero_lem_892, aux_eq_zero_lem_1076]

private theorem aux_eq_lem_15574 (S : L) : aux_sym_2804 (aux_sym_294 S) = √(val S) := by
  rw [← aux_eq_lem_10643 S, Real.sqrt_sq (aux_sym_6881 _)]

private theorem integral_eq_lem_80 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t, a < t → t ≤ b → f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
    rw [uIoc_of_le hab] at ht; exact h t ht.1 ht.2)

private theorem aux_lem_10306 (x : aux_sym_6440 L) (S : L) : Antitone fun t => val (S ⊓ x.step t) :=
  aux_lem_14652 fun _ _ h => inf_le_inf_left _ (x.anti h)

private theorem aux_le_lem_541 {v : ℝ} (aux_sym_6589 : 0 ≤ v) : Antitone fun t : ℝ => if t ≤ 0 then v else 0 := by
  intro a b hab
  dsimp only
  split_ifs <;> linarith

private theorem integral_le_lem_32 {v : ℝ} (aux_sym_6589 : 0 ≤ v) {n : ℝ} (hn : 0 ≤ n) :
    ∫ t in (-n)..n, (if t ≤ 0 then v else 0) = n * v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (aux_le_lem_541 aux_sym_6589).intervalIntegrable (aux_le_lem_541 aux_sym_6589).intervalIntegrable,
    integral_eq_lem_80 (g := fun _ => v) (by linarith) fun t _ h => by simp [h],
    integral_eq_lem_80 (g := fun _ => 0) hn fun t h _ => by simp [h]]
  simp

theorem aux_le_lem_5095 (S : L) (x : aux_sym_6440 L) : aux_sym_6129 (aux_sym_294 S) x ≤ aux_sym_2804 x * √(val S) :=
  (le_abs_self _).trans ((aux_le_lem_2748 _ _).trans (by rw [aux_eq_lem_15574, mul_comm]))

theorem aux_lem_832 {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ}
    (hR : 0 ≤ R) :
    AuxNs639 fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  have lo : ∀ a ≤ -R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊤ : L) :=
    fun a ha => ite_eq_left ha
  have hi : ∀ a > R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊥ : L) := fun a ha =>
    (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))
  have mid : ∀ a, -R < a → a ≤ R → (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = s a :=
    fun a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have aux_sym_5420 : Antitone fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else (⊥ : L) := by
    intro a b hab
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact anti hab | (exfalso; linarith)
  refine ⟨aux_sym_5420, fun a => ?_, ?_, ?_, (integrable_lem_3 aux_sym_5420 lo hi).1,
    (integrable_lem_3 aux_sym_5420 lo hi).2⟩
  · refine le_antisymm (le_iInf₂ fun b hb => aux_sym_5420 (le_of_lt hb)) ?_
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
variable {s : ℝ → L} (hd : AuxNs5174 P d) (anti : Antitone s) (max : ∀ a, AuxNs3272 P d a (s a)) {R : ℝ}
  {x : aux_sym_6440 L} (hx : AuxNs381 x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem aux_le_lem_572 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    aux_sym_6129 (aux_sym_294 (s a)) x ≤ d (s a) ∧ aux_sym_6129 (aux_sym_294 (s a)) x - aux_sym_6129 (aux_sym_294 ⊤) x ≤ d (s a) - d ⊤ := by
  have hR : 0 ≤ R := by linarith
  have F : ∀ S, aux_sym_6129 (aux_sym_294 S) x = -R * val S + ∫ b in (-R)..R, val (x.step b ⊓ S) := fun S => by
    rw [aux_sym_876, integral_eq_lem_85 hR (hx.low _ le_rfl) hx.high, aux_eq_lem_8348]
    simp only [aux_eq_lem_4130]
  have ii : ∀ (S : L) (u v : ℝ), IntervalIntegrable (fun b => val (x.step b ⊓ S)) volume u v :=
    fun S u v => (aux_lem_14652 fun b c hbc => inf_le_inf_right _ (x.anti hbc)).intervalIntegrable
  have S1 := integral_eq_lem_13 anti max h₂
  have aux_sym_7370 := integral_eq_lem_13 anti max (show -R ≤ R by linarith)
  have aux_sym_5270 := (max R).2 ⊥ hd.bot_mem
  rw [hd.bot, aux_sym_7861.val_bot] at aux_sym_5270
  have aux_sym_5336 := (max (-R)).2 ⊤ hd.top_mem
  have aux_sym_4940 := F (s a)
  have aux_sym_9622 := F ⊤
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ a) (ii _ a _),
    integral_eq_lem_80 h₁.le (g := fun _ => val (s a)) fun b h1 h2 => by
      rw [mid b h1 (h2.trans h₂), inf_eq_right.2 (anti h2)],
    integral_eq_lem_80 h₂ (g := fun b => val (s b)) fun b h1 h2 => by
      rw [mid b (h₁.trans h1) h2, inf_eq_left.2 (anti h1.le)],
    intervalIntegral.integral_const, smul_eq_mul] at aux_sym_4940
  rw [integral_eq_lem_80 (by linarith) (g := fun b => val (s b)) fun b h1 h2 => by
    rw [inf_top_eq, mid b h1 h2]] at aux_sym_9622
  constructor <;> linarith

theorem aux_le_lem_8505 (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : aux_sym_6440 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_6 d y ≤ B * aux_sym_2804 y) :
    aux_sym_2804 x ≤ |B| := by
  have aux_sym_9877 : ∀ c, x.step c ∈ P := fun c => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; exact hd.top_mem
    rcases le_or_gt c R with h2 | h2
    · rw [mid c h1 h2]; exact (max c).1
    · rw [hx.high c h2]; exact hd.bot_mem
  have aux_sym_918 : ∀ c, -R < c → aux_sym_6129 (aux_sym_294 (x.step c)) x ≤ d (x.step c) := fun c hc => by
    rcases le_or_gt c R with h2 | h2
    · rw [mid c hc h2]; exact (aux_le_lem_572 hd anti max hx mid hc h2).1
    · rw [hx.high c h2, aux_eq_zero_lem_1174, hd.bot]
  have aux_sym_3199 : ∀ c ≤ R, aux_sym_6129 (aux_sym_294 (x.step c)) x - aux_sym_6129 (aux_sym_294 ⊤) x ≤ d (x.step c) - d ⊤ := fun c hc => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; simp
    · rw [mid c h1 hc]; exact (aux_le_lem_572 hd anti max hx mid h1 hc).2
  have bound : ∀ δ : ℝ, 0 < δ → δ ≤ R →
      aux_sym_2804 x ^ 2 ≤ |B| * aux_sym_2804 x + (|B| + aux_sym_2804 x) * √(2 * (R + δ) * (δ * aux_sym_127 L)) := by
    intro δ hδ h_step_50717
    have fin := hx.aux_lem_13000 hδ
    have h_step_48895 : ∀ a, (x.aux_decl_82 δ 0 hδ).step a = x.step (δ * ⌈a / δ⌉) := fun a => by simp
    have aux_sym_8595 : ∀ a, a ≤ δ * ⌈a / δ⌉ := fun a => (div_le_iff₀' hδ).1 (Int.le_ceil _)
    have h_step_8034 : ∀ a, δ * ⌈a / δ⌉ < a + δ := fun a => by
      nlinarith [Int.ceil_lt_add_one (a / δ), mul_div_cancel₀ a hδ.ne']
    have aux_sym_6793 : aux_sym_6129 x (x.aux_decl_82 δ 0 hδ) ≤ B * aux_sym_2804 (x.aux_decl_82 δ 0 hδ) := by
      rw [aux_sym_876, aux_eq_lem_15238]
      refine (aux_le_lem_4515 (aux_eq_zero_lem_1174 x) hd.bot fin (fun a ha => ?_) (fun a ha => ?_)).trans
        (hB _ fin fun a => by rw [h_step_48895]; exact aux_sym_9877 _)
      · simp only [h_step_48895]; exact aux_sym_918 _ (by linarith [aux_sym_8595 a])
      · simp only [h_step_48895]; exact aux_sym_3199 _ (by linarith [h_step_8034 a])
    have h_step_45126 : ∀ a, (x.aux_sym_366 (-δ)).step a ≤ (x.aux_decl_82 δ 0 hδ).step a := fun a => by
      rw [aux_sym_3903, h_step_48895]; exact x.anti (by linarith [h_step_8034 a])
    have aux_sym_7205 : x.aux_sym_181 - (x.aux_decl_82 δ 0 hδ).aux_sym_181 ≤ δ * aux_sym_127 L := by
      have k := aux_le_lem_7189 h_step_45126
      rw [aux_eq_lem_11344] at k
      linarith
    have h_step_21390 : ∫ p, |p.1 - p.2| ∂aux_decl_825 (x.aux_decl_82 δ 0 hδ) x = x.aux_sym_181 - (x.aux_decl_82 δ 0 hδ).aux_sym_181 := by
      rw [integral_eq_lem_87 (x.aux_decl_82 δ 0 hδ) x, integral_eq_lem_109 (x.aux_decl_82 δ 0 hδ) x,
        ← integral_sub (integrable_lem_50 _ _) (integrable_lem_87 _ _)]
      exact integral_congr_ae ((aux_le_lem_3372 (aux_le_lem_3295 x hδ)).mono fun p hp =>
        (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _))
    have aux_sym_6029 : dist (x.aux_decl_82 δ 0 hδ) x ^ 2 ≤ 2 * (R + δ) * (δ * aux_sym_127 L) := by
      have k := (integral_dist_le_lem_3 (hx.aux_decl_82 hδ) (hx.mono (by linarith : R ≤ R + δ))).1
      rw [h_step_21390] at k
      exact k.trans (mul_le_mul_of_nonneg_left aux_sym_7205 (by linarith))
    have aux_sym_5441 : dist x (x.aux_decl_82 δ 0 hδ) ≤ √(2 * (R + δ) * (δ * aux_sym_127 L)) := by
      rw [dist_comm]; exact (le_abs_self _).trans (Real.abs_le_sqrt aux_sym_6029)
    have aux_sym_7635 := dist_le_lem_5 x x (x.aux_decl_82 δ 0 hδ)
    rw [aux_sym_2604] at aux_sym_7635
    have ny : aux_sym_2804 (x.aux_decl_82 δ 0 hδ) ≤ aux_sym_2804 x + dist x (x.aux_decl_82 δ 0 hδ) :=
      (dist_triangle_left _ 0 x).trans_eq (add_comm _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (aux_sym_6881 (x.aux_decl_82 δ 0 hδ)),
      mul_le_mul_of_nonneg_left ny (abs_nonneg B), mul_le_mul_of_nonneg_left aux_sym_5441 (aux_sym_6881 x),
      mul_le_mul_of_nonneg_left aux_sym_5441 (abs_nonneg B)]
  have main : aux_sym_2804 x ^ 2 ≤ |B| * aux_sym_2804 x := by
    have cont : Continuous fun δ : ℝ =>
        |B| * aux_sym_2804 x + (|B| + aux_sym_2804 x) * √(2 * (R + δ) * (δ * aux_sym_127 L)) := by fun_prop
    have T := (cont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat R)
    simp only [add_zero, zero_mul, mul_zero, Real.sqrt_zero] at T
    refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun k hk => bound _ ?_ ?_⟩)
    · exact div_pos hR (by exact_mod_cast hk)
    · exact div_le_self hR.le (by exact_mod_cast hk)
  nlinarith [aux_sym_6881 x, abs_nonneg B]
end Cut

private theorem aux_sym_4172 {C : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (mF : ∀ n, Measurable (F n))
    (mG : Measurable G) (aux_sym_4746 : ∀ t > 0, 0 ≤ G t) (ev : ∀ t, ∀ᶠ n in atTop, F n t = G t)
    (hF : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (F n t) ≤ ENNReal.ofReal C) :
    IntegrableOn G (Ioi 0) := by
  refine And.intro mG.aestronglyMeasurable ((hasFiniteIntegral_iff_ofReal
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ aux_sym_4746))).2 (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := C))))
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (G t)
      = ∫⁻ t in Ioi 0, liminf (fun n => ENNReal.ofReal (F n t)) atTop := lintegral_congr fun t => by
        rw [liminf_congr ((ev t).mono fun n h => congrArg ENNReal.ofReal h), liminf_const]
    _ ≤ _ := lintegral_liminf_le fun n => (mF n).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hF)

theorem integrable_lem_45 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → aux_sym_6440 L}
    (hx : ∀ n, aux_sym_2804 (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (aux_sym_127 L - val (s a))) (Iio 0) := by
  have ev : ∀ t, ∀ᶠ n : ℕ in atTop, (x n).step t = s t := fun t =>
    (eventually_ge_atTop ⌈|t|⌉₊).mono fun n hn => by
      have := (Nat.le_ceil |t|).trans (Nat.cast_le.2 hn)
      exact mid n t (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have sq : ∀ n, ENNReal.ofReal (aux_sym_2804 (x n) ^ 2) ≤ ENNReal.ofReal (C ^ 2) := fun n =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (aux_sym_6881 _) (hx n) 2)
  have aux_sym_6589 := aux_lem_14652 anti
  refine ⟨aux_sym_4172 (fun n => measurable_id.mul (aux_lem_14652 (x n).anti).measurable)
    (measurable_id.mul aux_sym_6589.measurable)
    (fun t ht => mul_nonneg ht.le (aux_sym_10201 _)) (fun t => (ev t).mono fun n h => by simp [h])
    fun n => (integral_ennreal_le_lem_2 _).trans (sq n), ?_⟩
  have hn := aux_sym_4172 (G := fun t => t * (aux_sym_127 L - val (s (-t)))) (fun n => measurable_id.mul
    (measurable_const.sub ((aux_lem_14652 (x n).anti).measurable.comp measurable_neg)))
    (measurable_id.mul (measurable_const.sub (aux_sym_6589.measurable.comp measurable_neg)))
    (fun t ht => mul_nonneg ht.le (sub_nonneg.2 (AuxStruct315.aux_le_lem_5883 le_top)))
    (fun t => (ev (-t)).mono fun n h => by simp [h]) fun n => (integral_ennreal_le_lem_8 _).trans (sq n)
  rw [← integrable_indicator_iff measurableSet_Iio]
  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1
  ext a
  by_cases ha : a < 0 <;> simp [indicator_apply, ha]

private theorem tendsto_nhds_lem_260 (S : L) (h : aux_sym_6440 L) : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..n,
    (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) atTop (𝓝 (aux_sym_6129 (aux_sym_294 S) h)) := by
  rw [integral_le_lem_47]
  exact intervalIntegral_tendsto_integral (integrable_le_lem_2 S h)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

section Max
variable (hd : AuxNs5174 P d) {h : aux_sym_6440 L} (max : ∀ a, AuxNs3272 P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem aux_le_lem_5353 {S : L} (hS : S ∈ P) : d S ≤ aux_sym_6129 (aux_sym_294 S) h := by
  have hu := aux_lem_10306 h S
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.infClosed hS (max b).1
  have vS := aux_sym_10201 S
  have comb : ∀ n : ℕ, d S ≤ (∫ t in (-(n : ℝ))..n,
      (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) + |B| * √(val (h.step n)) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have w := integral_le_lem_27
      (V := fun t => -(d (S ⊓ h.step t) - t * val (S ⊓ h.step t))) hu (by linarith : -(n : ℝ) ≤ n)
      fun b c hbc => by
        have aux_sym_10448 := hd.sup _ (mem b) _ (max c).1
        have aux_sym_4537 := (max c).2 _ (P.supClosed (mem b) (max c).1)
        have e1 : S ⊓ h.step b ⊓ h.step c = S ⊓ h.step c := by
          rw [inf_assoc, inf_eq_right.2 (h.anti hbc)]
        have aux_sym_1403 := AuxStruct315.aux_sym_4634 (S ⊓ h.step b) (h.step c)
        rw [e1] at aux_sym_10448 aux_sym_1403
        linear_combination aux_sym_10448 + aux_sym_4537 + c * aux_sym_1403
    have aux_sym_10448 := hd.sup _ hS _ (max (-n)).1
    have aux_sym_4537 := (max (-n)).2 _ (P.supClosed hS (max (-n)).1)
    have aux_sym_1403 := congrArg ((-(n : ℝ)) * ·) (AuxStruct315.aux_sym_4634 S (h.step (-n)))
    have h1 := hB _ (mem n)
    have h2 : B * √(val (S ⊓ h.step n)) ≤ |B| * √(val (h.step n)) := by
      gcongr <;> first | exact le_abs_self B | exact AuxStruct315.aux_le_lem_5883 inf_le_right
    have h3 : 0 ≤ n * val (S ⊓ h.step n) := mul_nonneg hn (aux_sym_10201 _)
    rw [intervalIntegral.integral_sub hu.intervalIntegrable (aux_le_lem_541 vS).intervalIntegrable,
      integral_le_lem_32 vS hn]
    linarith
  have T := (tendsto_nhds_lem_260 S h).add
    (((Real.continuous_sqrt.tendsto 0).comp (tendsto_nhds_lem_78 h)).const_mul |B|)
  rw [Real.sqrt_zero, mul_zero, add_zero] at T
  exact ge_of_tendsto T (Eventually.of_forall comb)

omit hB in
theorem aux_le_lem_401 (a : ℝ) : aux_sym_6129 (aux_sym_294 (h.step a)) h ≤ d (h.step a) := by
  have vS := aux_sym_10201 (h.step a)
  refine le_of_tendsto (tendsto_nhds_lem_260 _ h) (eventually_atTop.2 ⟨⌈|a|⌉₊, fun n hn => ?_⟩)
  have hn' : |a| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : -(n : ℝ) ≤ a := by linarith [neg_abs_le a]
  have h2 : a ≤ n := by linarith [le_abs_self a]
  have ii := fun u v => (aux_lem_10306 h (h.step a)).intervalIntegrable (μ := volume) (a := u) (b := v)
  rw [intervalIntegral.integral_sub (ii _ _) (aux_le_lem_541 vS).intervalIntegrable,
    integral_le_lem_32 vS (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (ii _ a)
    (ii a _)]
  have S1 := integral_eq_lem_13 h.anti max h2
  have aux_sym_5270 := (max n).2 ⊥ hd.bot_mem
  rw [hd.bot, aux_sym_7861.val_bot] at aux_sym_5270
  rw [integral_eq_lem_80 h1 (g := fun _ => val (h.step a)) fun t _ ht => by rw [inf_eq_left.2 (h.anti ht)],
    integral_eq_lem_80 h2 (g := fun t => val (h.step t)) fun t ht _ => by rw [inf_eq_right.2 (h.anti ht.le)],
    intervalIntegral.integral_const, smul_eq_mul]
  linarith
end Max

theorem aux_le_lem_8659 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : aux_sym_6440 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_6 d y ≤ B * aux_sym_2804 y)
    {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have k := hB (aux_sym_294 S) (AuxNs6445.aux_lem_22064 S) (fun a => by
    rw [aux_sym_4019]
    split_ifs <;> assumption)
  rwa [AuxNs6445.aux_eq_lem_6874 h0, aux_eq_lem_15574] at k

theorem AuxNs5174.aux_lem_17194 (hd : AuxNs5174 P d) {B : ℝ}
    (hB : ∀ y : aux_sym_6440 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_6 d y ≤ B * aux_sym_2804 y) :
    ∃ h : aux_sym_6440 L, (∀ S ∈ P, d S ≤ aux_sym_6129 (aux_sym_294 S) h) ∧
      (∀ a, h.step a ∈ P ∧ d (h.step a) = aux_sym_6129 (aux_sym_294 (h.step a)) h) ∧ aux_sym_2804 h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.aux_lem_292
  have hB' : ∀ S ∈ P, d S ≤ B * √(val S) := fun S hS =>
    aux_le_lem_8659 hd.bot hd.bot_mem hd.top_mem hB hS
  let aux_sym_10735 : ℕ → aux_sym_6440 L := fun n => aux_sym_6440.aux_decl_157 _ (aux_lem_832 anti left (R := (n : ℝ) + 1) (by positivity))
  have aux_sym_4323 : ∀ n : ℕ, AuxNs381 (aux_sym_10735 n) ((n : ℝ) + 1) := fun n =>
    ⟨fun a ha => ite_eq_left ha,
      fun a ha => (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))⟩
  have cm : ∀ (n : ℕ) a, -((n : ℝ) + 1) < a → a ≤ (n : ℝ) + 1 → (aux_sym_10735 n).step a = s a :=
    fun n a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have cn : ∀ n, aux_sym_2804 (aux_sym_10735 n) ≤ |B| := fun n =>
    aux_le_lem_8505 hd anti max (aux_sym_4323 n) (cm n) (by positivity) hB
  have sq := integrable_lem_45 anti cn cm
  let h : aux_sym_6440 L := ⟨s, anti, left, top, bot, sq.1, sq.2⟩
  refine ⟨h, fun S hS => aux_le_lem_5353 hd max hB' hS, fun a => ⟨(max a).1,
    le_antisymm (aux_le_lem_5353 hd max hB' (max a).1) (aux_le_lem_401 hd max a)⟩, ?_⟩
  have h_step_52716 : ∀ (n : ℕ) a, -((n : ℝ≥0) : ℝ) < a → a ≤ ((n : ℝ≥0) : ℝ) →
      (h.aux_decl_133 n).step a = s a := fun n a h1 h2 => by
    rw [aux_sym_7525]
    simp only [not_le.2 h1, h2, ↓reduceIte]
    try rfl
  have T := (tendsto_nhds_lem_263 h).const_add |B|
  rw [add_zero] at T
  refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have aux_sym_3044 : dist (h.aux_decl_133 n) 0 ≤ |B| := aux_le_lem_8505 hd anti max (of_nnreal_lem_371 h n) (h_step_52716 n)
    (by exact_mod_cast (show 0 < n by omega)) hB
  have t := dist_triangle h (h.aux_decl_133 n) 0
  show dist h 0 ≤ _
  linarith

end AuxNs6445
end aux_sym_4249
