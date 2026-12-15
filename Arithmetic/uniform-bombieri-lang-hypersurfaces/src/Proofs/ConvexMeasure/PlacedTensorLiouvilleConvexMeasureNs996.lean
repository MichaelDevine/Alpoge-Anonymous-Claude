module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCutIntegralLe76
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1678
import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq1230

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
open CoreArithmeticNs3666
def ConvexMeasureNs996 (deg : L → EReal) (h : FilteredRingGrading L) : Prop :=
  (∀ S, deg S ≤ (tensorLiouvilleDef_126 (propIndicator S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (tensorLiouvilleDef_126 (propIndicator (h.step a)) h : ℝ)
structure ConvexMeasureNs558 (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  ideal_exists_lem_88 : @UpperSemicontinuous L _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem ConvexMeasureNs558.convex_measure_iff_lem_290 {deg : L → EReal} (hd : ConvexMeasureNs558 deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem ConvexMeasureNs558.core_arithmetic_le_lem_884 {deg : L → EReal} (hd : ConvexMeasureNs558 deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, ConvexMeasureNs2062.convexMeasureDef_34 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, sum_ne_zero_of_abs_lem⟩ := Metric.eventually_nhds_iff.1 (hd.ideal_exists_lem_88 T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (sum_ne_zero_of_abs_lem (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem ConvexMeasureNs558.abs_le_lem_860 {deg : L → EReal} (hd : ConvexMeasureNs558 deg) (B : ℝ) (hB : ∀ x : FilteredRingGrading L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integralDef_30 (fun S => (deg S).toReal) x ≤ B * norm_integral_eq_of_measurable_lem x) :
    ∃ h : FilteredRingGrading L, ConvexMeasureNs996 deg h ∧ norm_integral_eq_of_measurable_lem h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.convex_measure_iff_lem_290
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : FilteredRingGrading L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integralDef_30 (fun S => (deg S).toReal) x ≤ B * norm_integral_eq_of_measurable_lem x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : ConvexMeasureNs2080.ConvexMeasureCutNs P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c sum_ne_zero_of_abs_lem => ?_, |B| * √(mass_2 L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.core_arithmetic_le_lem_884 fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := sum_ne_zero_of_abs_lem ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (ConvexMeasureNs2080.convex_measure_le_lem_3524 h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (convex_measure_le_lem_156 S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.core_arithmetic_eq_lem_13310 hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem sum_mem_lem_20 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem abs_le_lem_860 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (ideal_exists_lem_88 : @UpperSemicontinuous L _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : FilteredRingGrading L), Antitone S →
      (∀ z, tensorLiouvilleDef_126 z x = ∑ i, w i * tensorLiouvilleDef_126 z (propIndicator (S i)) - c * z.integrable_integral_eq_of_tendsto_lem) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * norm_integral_eq_of_measurable_lem x : ℝ)) :
    ∃ h : FilteredRingGrading L, ConvexMeasureNs996 deg h := by
  refine (ConvexMeasureNs558.abs_le_lem_860 ⟨h0, h1, hT, sup, ideal_exists_lem_88⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := convex_measure_le_lem_3354 fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integralDef_30 f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [ConvexMeasureNs2080.convex_measure_prop_of_sum_lem_30 hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [convex_measure_eq_lem_500, convex_measure_lt_lem_368, sum _ (ConvexMeasureNs2080.convex_measure_eq_zero_lem_618 z), convex_measure_eq_lem_2104]
    simp only [convex_measure_eq_lem_500 z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← sum_mem_lem_20, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def defect (deg : L → EReal) (h x : FilteredRingGrading L) : ℝ≥0∞ :=
  ∫⁻ a, (((tensorLiouvilleDef_126 (propIndicator (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg deg_tot_deg_le_lem_6 : L → EReal} {h h' : FilteredRingGrading L}
theorem ConvexMeasureNs996.integral_eq_lem_234 (H : ConvexMeasureNs996 deg h)
    (ideal_exists_lem_88 : @UpperSemicontinuous L _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.integrable_integral_eq_of_tendsto_lem : ℝ) := by
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  refine le_antisymm (convex_measure_eq_lem_2104 h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => ConvexMeasureNs2062.convexMeasureDef_34 (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [ConvexMeasureNs2062.convex_measure_eq_lem_1834 le_top, mass_2, sub_self] using (tendsto_mono_eq_lem h).const_sub (mass_2 L)
  have lim : Tendsto (fun n : ℕ => tensorLiouvilleDef_126 (propIndicator (h.step (-n))) h) atTop (𝓝 h.integrable_integral_eq_of_tendsto_lem) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => convex_measure_eq_lem_2104 h ▸ abs_le_lem_810 (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (norm_integral_eq_of_measurable_lem h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (ideal_exists_lem_88 ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem convex_measure_iff_lem_324 {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem ConvexMeasureNs996.convex_measure_eq_lem_7236 (hd : ConvexMeasureNs558 deg) (H : ConvexMeasureNs996 deg h) :
    ConvexMeasureNs2080.ConvexMeasureNs1678 fun S => (((tensorLiouvilleDef_126 (propIndicator S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [ConvexMeasureNs2080.convex_measure_eq_zero_lem_618, hd.bot], by simp [H.integral_eq_lem_234 hd.ideal_exists_lem_88, convex_measure_eq_lem_2104], ?_⟩
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  have cont : Continuous fun S : L => tensorLiouvilleDef_126 (propIndicator S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => abs_le_lem_810 S T h) ?_)
    have lim : Tendsto (fun S => ConvexMeasureNs2062.convexMeasureDef_34 S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (norm_integral_eq_of_measurable_lem h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.ideal_exists_lem_88).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using convex_measure_iff_lem_324 r.coe_nonneg
theorem ConvexMeasureNs996.convex_measure_exists_lem_248 (hd : ConvexMeasureNs558 deg) (H : ConvexMeasureNs996 deg h) : LowerSemicontinuous (defect deg h) :=
  (H.convex_measure_eq_lem_7236 hd).convex_measure_eq_lem_2790
theorem ConvexMeasureNs996.convex_measure_exists_lem_146 (hd : ConvexMeasureNs558 deg) (H : ConvexMeasureNs996 deg h) (x : FilteredRingGrading L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : FilteredRingGrading L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ defect deg h y ≤ defect deg h x := (H.convex_measure_eq_lem_7236 hd).sum_prod_ne_zero_of_mvpoly_poly_lem x hε
end FilteredRingGrading

end PlacedTensorLiouville
