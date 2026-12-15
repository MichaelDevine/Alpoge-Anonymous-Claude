module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCutIntegrableEq96
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1678Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq1230Part2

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
  ideal_exists_lem_88 : @UpperSemicontinuous L _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L)).toUniformSpace.toTopologicalSpace _
    deg

private theorem core_arithmetic_le_lem_884 {deg : L → EReal}
    (ideal_exists_lem_88 : @UpperSemicontinuous L _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, ConvexMeasureNs2062.convexMeasureDef_34 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) :
    (c : EReal) ≤ deg T := by
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  by_contra! hlt
  obtain ⟨r, hr1, norm_le_lem_480⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (ideal_exists_lem_88 T r hr1)
  obtain ⟨S, hS, IsPolyCoeffNatDegLePred6⟩ := h (min δ (c - r)) (lt_min hδ (sub_pos.2 (mod_cast norm_le_lem_480)))
  have : c - min δ (c - r) < r := mod_cast IsPolyCoeffNatDegLePred6.trans (hball (hS.trans_le (min_le_left _ _)))
  linarith [min_le_right δ (c - r)]

private theorem ConvexMeasureNs558.convex_measure_iff_lem_290 {deg : L → EReal} (hd : ConvexMeasureNs558 deg) : ∃ P : Sublattice L,
    (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧ ∀ a ∈ P, ∀ b ∈ P,
      (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have key : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := by
    intro a b ha hb
    constructor <;> intro h0 <;> simpa [h0, ha, hb] using hd.sup a b
  refine ⟨{ carrier := {S | deg S ≠ ⊥}
            supClosed' := fun a ha b hb => (key a b ha hb).1
            infClosed' := fun a ha b hb => (key a b ha hb).2 }, fun S => Iff.rfl,
    fun a ha b hb => ?_⟩
  obtain ⟨hs, hi⟩ := key a b ha hb
  have h' := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) hs, ← EReal.coe_toReal (hd.ne_top _) hi] at h'
  exact_mod_cast h'

theorem ConvexMeasureNs558.abs_le_lem_860 {deg : L → EReal} (hd : ConvexMeasureNs558 deg) (B : ℝ)
    (hB : ∀ x : FilteredRingGrading L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integralDef_30 (fun S => (deg S).toReal) x ≤ B * norm_integral_eq_of_measurable_lem x) :
    ∃ h : FilteredRingGrading L, ConvexMeasureNs996 deg h ∧ norm_integral_eq_of_measurable_lem h ≤ |B| := by
  obtain ⟨P, hP, hsup⟩ := hd.convex_measure_iff_lem_290
  set d : L → ℝ := fun S => (deg S).toReal
  have hcoe : ∀ S ∈ P, deg S = (d S : EReal) :=
    fun S hS => (EReal.coe_toReal (hd.ne_top S) ((hP S).1 hS)).symm
  have h0 : d ⊥ = 0 := by simp [d, hd.bot]
  have bot : ⊥ ∈ P := (hP ⊥).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (hP ⊤).2 hd.top
  have hB' : ∀ y : FilteredRingGrading L, (Set.range y.step).Finite → (∀ a, y.step a ∈ P) →
      integralDef_30 d y ≤ B * norm_integral_eq_of_measurable_lem y := fun y hy h_step_hyp_56252 => hB y hy fun a => (hP _).1 (h_step_hyp_56252 a)
  have hR : ConvexMeasureNs2080.ConvexMeasureCutNs P d :=
    { bot_mem := bot
      top_mem := top
      bot := h0
      sup := hsup
      ideal_exists_lem_88 := fun T c hc => by
        have hle : (c : EReal) ≤ deg T := core_arithmetic_le_lem_884 hd.ideal_exists_lem_88 fun ε hε => by
          obtain ⟨S, hS, h1, h2⟩ := hc ε hε
          exact ⟨S, h1, by rw [hcoe S hS]; exact_mod_cast h2⟩
        have hT : T ∈ P := (hP T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hle)
        exact ⟨hT, by rw [hcoe T hT] at hle; exact_mod_cast hle⟩
      bdd := ⟨|B| * √(mass_2 L), fun S hS =>
        (ConvexMeasureNs2080.convex_measure_le_lem_3524 h0 bot top hB' hS).trans <| by
          gcongr; exacts [le_abs_self B, CoreArithmeticExtendNs4.convex_measure_le_lem_156 S]⟩ }
  obtain ⟨h, hle, core_arithmetic_exists_lem_630, hn⟩ := hR.core_arithmetic_eq_lem_13310 hB'
  refine ⟨h, ⟨fun S => ?_, fun a => ?_⟩, hn⟩
  · by_cases hS : S ∈ P
    · rw [hcoe S hS]; exact_mod_cast hle S hS
    · simp [not_not.1 (mt (hP S).2 hS)]
  · rw [hcoe _ (core_arithmetic_exists_lem_630 a).1, (core_arithmetic_exists_lem_630 a).2]

private theorem sum_mem_lem_20 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) :=
  (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s).symm

theorem abs_le_lem_860 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (ideal_exists_lem_88 : @UpperSemicontinuous L _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L)).toUniformSpace.toTopologicalSpace _
      deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : FilteredRingGrading L), Antitone S →
      (∀ z, tensorLiouvilleDef_126 z x = ∑ i, w i * tensorLiouvilleDef_126 z (propIndicator (S i)) - c * z.integrable_integral_eq_of_tendsto_lem) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * norm_integral_eq_of_measurable_lem x : ℝ)) :
    ∃ h : FilteredRingGrading L, ConvexMeasureNs996 deg h := by
  set d : L → ℝ := fun S => (deg S).toReal
  have h_deriv_hyp_28 : d ⊥ = 0 := by simp [d, h0]
  refine (ConvexMeasureNs558.abs_le_lem_860 ⟨h0, h1, hT, sup, ideal_exists_lem_88⟩ B fun x hx coeff_ne_zero_of_val_lem => ?_).imp fun h hh => hh.1
  obtain ⟨n, β, hβ, htop, hxs⟩ := convex_measure_le_lem_3354 hx
  let S : Fin (n + 1) → L := fun i => x.step (β i)
  let w : Fin (n + 1) → ℝ≥0 :=
    Fin.cons (β 0).toNNReal fun i : Fin n => (β i.succ - β i.castSucc).toNNReal
  let c : ℝ≥0 := (-β 0).toNNReal
  have hw : ∀ i : Fin n, ((β i.succ - β i.castSucc).toNNReal : ℝ) = β i.succ - β i.castSucc :=
    fun i => Real.coe_toNNReal _ (sub_nonneg.2 (hβ.monotone (Fin.castSucc_le_succ i)))
  have key : ∀ f : L → ℝ, f ⊥ = 0 → integralDef_30 f x = ∑ i, (w i : ℝ) * f (S i) - (c : ℝ) * f ⊤ := by
    intro f hf
    rw [ConvexMeasureNs2080.convex_measure_prop_of_sum_lem_30 hβ htop hxs hx hf, Fin.sum_univ_succ]
    simp only [w, S, c, Fin.cons_zero, Fin.cons_succ, hw, htop]
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    linear_combination (-f ⊤) * max_zero_sub_max_neg_zero_eq_self (β 0)
  have IsPolyCoeffNatDegLePred6 : ∀ T, deg T ≠ ⊥ → deg T = (d T : EReal) :=
    fun T hT' => (EReal.coe_toReal (hT T) hT').symm
  have hchain := hB (n + 1) S w c x (fun i j hij => x.anti (hβ.monotone hij)) fun z => by
    rw [convex_measure_eq_lem_500 z x, convex_measure_lt_lem_368 x z, key (fun T => tensorLiouvilleDef_126 (propIndicator T) z) (ConvexMeasureNs2080.convex_measure_eq_zero_lem_618 z)]
    rw [convex_measure_eq_lem_2104]
    simp only [convex_measure_eq_lem_500 (propIndicator _) z]
  have e : ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ =
      ((∑ i, (w i : ℝ) * d (S i) - c * d ⊤ : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← sum_mem_lem_20, EReal.coe_mul, ← IsPolyCoeffNatDegLePred6 ⊤ h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, ← IsPolyCoeffNatDegLePred6 _ (coeff_ne_zero_of_val_lem _)]
  rw [key d h_deriv_hyp_28]
  exact_mod_cast e ▸ hchain

def defect (deg : L → EReal) (h x : FilteredRingGrading L) : ℝ≥0∞ :=
  ∫⁻ a, (((tensorLiouvilleDef_126 (propIndicator (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg deg_tot_deg_le_lem_6 : L → EReal} {h h' : FilteredRingGrading L}

private theorem convex_measure_exists_lem_74 (x : FilteredRingGrading L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, ConvexMeasureNs2062.convexMeasureDef_34 (x.step a) ⊤ < ε := by
  have hm : Monotone fun n : ℕ => x.step (-(n : ℝ)) :=
    fun m n hmn => x.anti (neg_le_neg (Nat.cast_le.2 hmn))
  have hsup : ⨆ n : ℕ, x.step (-(n : ℝ)) = ⊤ := by
    rw [eq_top_iff, ← x.top]
    exact iSup_le fun a => (exists_nat_ge (-a)).elim fun n hn =>
      le_iSup_of_le n (x.anti (by linarith))
  have hlim := hsup ▸ CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨-(N : ℝ), ?_⟩
  rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 le_top]
  linarith [(abs_lt.1 (hN N le_rfl)).1]

private theorem abs_exists_lem_346 (x : FilteredRingGrading L) (T : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S, ConvexMeasureNs2062.convexMeasureDef_34 S T < δ → |tensorLiouvilleDef_126 (propIndicator S) x - tensorLiouvilleDef_126 (propIndicator T) x| < ε := by
  have hn : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  refine ⟨(ε / (norm_integral_eq_of_measurable_lem x + 1)) ^ 2, by positivity, fun S hS => (abs_le_lem_810 S T x).trans_lt ?_⟩
  have := (lt_div_iff₀ (by positivity)).1 ((Real.sqrt_lt' (by positivity)).2 hS)
  nlinarith [Real.sqrt_nonneg (ConvexMeasureNs2062.convexMeasureDef_34 S T)]

theorem ConvexMeasureNs996.integral_eq_lem_234 (H : ConvexMeasureNs996 deg h)
    (ideal_exists_lem_88 : @UpperSemicontinuous L _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) :
    deg ⊤ = (h.integrable_integral_eq_of_tendsto_lem : ℝ) := by
  rw [← convex_measure_eq_lem_2104 h]
  refine le_antisymm (H.1 ⊤) (core_arithmetic_le_lem_884 ideal_exists_lem_88 fun ε hε => ?_)
  obtain ⟨δ, hδ, h_step_hyp_47996⟩ := abs_exists_lem_346 h ⊤ hε
  obtain ⟨a, ha⟩ := convex_measure_exists_lem_74 h (lt_min hε hδ)
  refine ⟨h.step a, ha.trans_le (min_le_left _ _), ?_⟩
  rw [H.2 a]
  have := abs_lt.1 (h_step_hyp_47996 _ (ha.trans_le (min_le_right _ _)))
  exact_mod_cast (show tensorLiouvilleDef_126 (propIndicator ⊤) h - ε < tensorLiouvilleDef_126 (propIndicator (h.step a)) h by linarith)

private theorem convex_measure_iff_lem_324 {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simpa using EReal.coe_ne_bot (e - r)
  | top => simp
  | coe g =>
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff]
    constructor <;> intro <;> linarith

private theorem ConvexMeasureNs996.convex_measure_eq_lem_7236 (hd : ConvexMeasureNs558 deg) (H : ConvexMeasureNs996 deg h) :
    ConvexMeasureNs2080.ConvexMeasureNs1678 fun S => (((tensorLiouvilleDef_126 (propIndicator S) h : ℝ) : EReal) - deg S).toENNReal where
  bot := by rw [ConvexMeasureNs2080.convex_measure_eq_zero_lem_618, hd.bot]; simp
  top := by rw [convex_measure_eq_lem_2104, H.integral_eq_lem_234 hd.ideal_exists_lem_88, ← EReal.coe_sub, sub_self]; simp
  matrix_linear_eventually_lem_52 := by
    let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y => ?_
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    have hpre : (fun S => (((tensorLiouvilleDef_126 (propIndicator S) h : ℝ) : EReal) - deg S).toENNReal) ⁻¹' Set.Iic y =
        {S | ((tensorLiouvilleDef_126 (propIndicator S) h - y.toReal : ℝ) : EReal) ≤ deg S} := by
      ext S
      simpa [ENNReal.ofReal_toReal hy] using convex_measure_iff_lem_324 (ENNReal.toReal_nonneg (a := y))
    rw [hpre]
    refine isClosed_of_closure_subset fun T hT => ?_
    rw [Metric.mem_closure_iff] at hT
    refine core_arithmetic_le_lem_884 hd.ideal_exists_lem_88 fun ε hε => ?_
    obtain ⟨δ, hδ, h_step_hyp_47996⟩ := abs_exists_lem_346 h T (half_pos hε)
    obtain ⟨S, hS, hTS⟩ := hT (min ε δ) (lt_min hε hδ)
    have hST : ConvexMeasureNs2062.convexMeasureDef_34 S T < min ε δ := by rwa [ConvexMeasureNs2062.convex_measure_le_lem_2826]
    refine ⟨S, hST.trans_le (min_le_left _ _), lt_of_lt_of_le ?_ hS⟩
    have := abs_lt.1 (h_step_hyp_47996 S (hST.trans_le (min_le_right _ _)))
    exact_mod_cast (show tensorLiouvilleDef_126 (propIndicator T) h - y.toReal - ε < tensorLiouvilleDef_126 (propIndicator S) h - y.toReal by linarith)

theorem ConvexMeasureNs996.convex_measure_exists_lem_248 (hd : ConvexMeasureNs558 deg) (H : ConvexMeasureNs996 deg h) : LowerSemicontinuous (defect deg h) :=
  (H.convex_measure_eq_lem_7236 hd).convex_measure_eq_lem_2790
theorem ConvexMeasureNs996.convex_measure_exists_lem_146 (hd : ConvexMeasureNs558 deg) (H : ConvexMeasureNs996 deg h) (x : FilteredRingGrading L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : FilteredRingGrading L, (Set.range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ defect deg h y ≤ defect deg h x :=
  (H.convex_measure_eq_lem_7236 hd).sum_prod_ne_zero_of_mvpoly_poly_lem x hε
end FilteredRingGrading

end PlacedTensorLiouville
