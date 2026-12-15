module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2080
open ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

structure ConvexMeasureCutNs (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  ideal_exists_lem_88 : ∀ T c, (∀ ε > 0, ∃ S ∈ P, convexMeasureDef_34 S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def ConvexMeasureNs1010 (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def IsConvexMeasureLePred12 (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem ConvexMeasureNs1010.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ}
    (h : a < a') {S S' : L}
    (hS : ConvexMeasureNs1010 P d a S) (hS' : ConvexMeasureNs1010 P d a' S') : S' ≤ S := by
  have h1 := hS.2 _ (P.sup_mem hS.1 hS'.1)
  have h2 := hS'.2 _ (P.inf_mem hS.1 hS'.1)
  rw [show val (S ⊔ S') = val S + val S' - val (S ⊓ S') by linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S S']] at h1
  have key : (a' - a) * val S' ≤ (a' - a) * val (S ⊓ S') := by linarith [sup S hS.1 S' hS'.1]
  exact ConvexMeasureNs2062.convex_measure_le_lem_460 inf_le_right (le_of_mul_le_mul_left key (sub_pos.2 h)) ▸
    inf_le_left

private theorem matrix_linear_le_lem_2264 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  linarith [h n, (div_lt_iff₀ (not_le.1 hx)).1 hn]

namespace ConvexMeasureCutNs
variable (hd : ConvexMeasureCutNs P d)
include hd

theorem convex_measure_le_of_tendsto_lem_4 {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => convexMeasureDef_34 (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.ideal_exists_lem_88 T c fun ε hε => ?_
  have h1 := lim.eventually (gt_mem_nhds hε)
  have h2 := hu.eventually (lt_mem_nhds (show c - ε < c by linarith))
  obtain ⟨i, hi, h_integrable_hyp_120, h2i⟩ := (hS.and (h1.and h2)).exists
  exact ⟨S i, hi.1, h_integrable_hyp_120, h2i.trans_le hi.2⟩

theorem convex_measure_eq_lem_24 (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * mass_2 L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  show d S - a * val S ≤ _
  nlinarith [hC S hS, neg_le_abs a, abs_nonneg a, CoreArithmeticExtendNs4.convex_measure_le_lem_4022 S, CoreArithmeticExtendNs4.convex_measure_le_lem_156 S]

private theorem convex_measure_le_lem_10 (a : ℝ) : ((fun S => d S - a * val S) '' (P : Set L)).Nonempty :=
  ⟨_, ⊥, hd.bot_mem, rfl⟩

theorem convex_measure_exists_lem_164 (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ IsConvexMeasureLePred12 P d a :=
  le_csSup (hd.convex_measure_eq_lem_24 a) ⟨S, hS, rfl⟩

private theorem convex_measure_le_lem_3268 {a : ℝ} {S : L} (hS : ConvexMeasureNs1010 P d a S) :
    IsConvexMeasureLePred12 P d a ≤ d S - a * val S :=
  csSup_le (convex_measure_le_lem_10 hd a) (by rintro _ ⟨U, hU, rfl⟩; exact hS.2 U hU)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ P, IsConvexMeasureLePred12 P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (convex_measure_le_lem_10 hd a) (show IsConvexMeasureLePred12 P d a - ε < IsConvexMeasureLePred12 P d a by linarith)
  exact ⟨S, hS, h⟩

theorem has_deriv_abs_exists_lem : Antitone (IsConvexMeasureLePred12 P d) := fun a b hab ↦
  csSup_le (convex_measure_le_lem_10 hd b) <| by
    rintro _ ⟨S, hS, rfl⟩
    show d S - b * val S ≤ _
    linarith [hd.convex_measure_exists_lem_164 a hS, mul_le_mul_of_nonneg_right hab (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 S)]

theorem abs_exists_of_has_deriv_lem {a r : ℝ} (h : HasDerivAt (IsConvexMeasureLePred12 P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, IsConvexMeasureLePred12 P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def (half_pos hη))
  have ht : 0 < δ / 2 := half_pos hδ
  have e1 := hball (y := δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith)
  have e2 := hball (y := -(δ / 2)) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos ht]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos ht] at e1 e2
  refine ⟨η / 2 * (δ / 2), by positivity, fun S hS hSn => abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [hd.convex_measure_exists_lem_164 (a + δ / 2) hS, hd.convex_measure_exists_lem_164 (a + -(δ / 2)) hS, (abs_le.1 e1).2,
      (abs_le.1 e2).2]

theorem convex_measure_le_lem_2732 {a : ℝ} (h : DifferentiableAt ℝ (IsConvexMeasureLePred12 P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, IsConvexMeasureLePred12 P d a - ε < d S - a * val S →
      IsConvexMeasureLePred12 P d a - ε < d T - a * val T → convexMeasureDef_34 S T < η := by
  obtain ⟨ε, hε, core_arithmetic_eq_lem_15176⟩ := hd.abs_exists_of_has_deriv_lem (a := a) (r := -deriv (IsConvexMeasureLePred12 P d) a)
    (by simpa using h.hasDerivAt) (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT hSn h_eq_hyp_5220 => ?_⟩
  have hu := P.sup_mem hS hT
  have hi := P.inf_mem hS hT
  have hm : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by
    rw [← mul_add, ← mul_add, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30]
  have val_iff_lem_340 := abs_le.1 (core_arithmetic_eq_lem_15176 _ hu (by linarith [hd.convex_measure_exists_lem_164 a hi, hd.sup S hS T hT]))
  have IsIdealIffPred14 := abs_le.1 (core_arithmetic_eq_lem_15176 _ hi (by linarith [hd.convex_measure_exists_lem_164 a hu, hd.sup S hS T hT]))
  show val (S ⊔ T) - val (S ⊓ T) < η
  linarith [val_iff_lem_340.1, val_iff_lem_340.2, IsIdealIffPred14.1, IsIdealIffPred14.2]

theorem convex_measure_exists_of_diff_lem {a : ℝ} (h : DifferentiableAt ℝ (IsConvexMeasureLePred12 P d) a) : ∃ S, ConvexMeasureNs1010 P d a S := by
  have hex : ∀ n : ℕ, ∃ S ∈ P, IsConvexMeasureLePred12 P d a - 1 / ((n : ℝ) + 1) < d S - a * val S :=
    fun n => hd.polynomial_rings_prop_of_mvpoly_poly_lem_470 a (by positivity)
  choose S hSP hSn using hex
  have hc : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, convexMeasureDef_34 (S m) (S n) < ε := by
    intro η hη
    obtain ⟨ε, hε, h_step_hyp_47996⟩ := hd.convex_measure_le_lem_2732 h hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun m hm n hn => h_step_hyp_47996 _ (hSP m) _ (hSP n) ?_ ?_⟩
    · linarith [hSn m, Nat.one_div_le_one_div (α := ℝ) hm]
    · linarith [hSn n, Nat.one_div_le_one_div (α := ℝ) hn]
  obtain ⟨T, hT⟩ := ConvexMeasureNs2062.tendsto_eq_lem_416 S hc
  have zmodDef_48 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ConvexMeasureNs2062.abs_le_lem_772 (S n) T) hT)
  obtain ⟨h_step_hyp_15638, h_step_hyp_26526⟩ := hd.convex_measure_le_of_tendsto_lem_4 (.of_forall fun n => ⟨hSP n, by linarith [hSn n]⟩) hT
    (((tendsto_const_nhds (x := IsConvexMeasureLePred12 P d a)).sub tendsto_one_div_add_atTop_nhds_zero_nat).add
      (zmodDef_48.const_mul a))
  exact ⟨T, h_step_hyp_15638, fun U hU => by linarith [hd.convex_measure_exists_lem_164 a hU]⟩

theorem abs_exists_lem_20 : Dense {a | ∃ S, ConvexMeasureNs1010 P d a S} := by
  have hmono : Monotone fun a => -IsConvexMeasureLePred12 P d a := fun a b hab => neg_le_neg (hd.has_deriv_abs_exists_lem hab)
  refine Dense.mono ?_ (Measure.dense_of_ae (μ := volume) hmono.ae_differentiableAt)
  exact fun a ha => hd.convex_measure_exists_of_diff_lem (by simpa using ha.neg)

theorem convex_measure_mem_lem_146 {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, ConvexMeasureNs1010 P d b (m b))
    (a : ℝ) : ConvexMeasureNs1010 P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have coeff_ne_zero_of_val_lem : Nonempty {b // b ∈ G ∩ Iio a} := by
    obtain ⟨b, hb, hb'⟩ := hG.exists_between (show a - 1 < a by linarith)
    exact ⟨⟨b, hb, hb'.2⟩⟩
  have hanti : Antitone fun i : {b // b ∈ G ∩ Iio a} => m i.1 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    exacts [ConvexMeasureNs1010.le hd.sup (show (i : ℝ) < j from hlt) (hm _ i.2.1) (hm _ j.2.1), le_rfl]
  rw [iInf_subtype']
  have hcoe : Tendsto (fun i : {b // b ∈ G ∩ Iio a} => (i : ℝ)) atTop (𝓝 a) := by
    refine tendsto_order.2
      ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun i => i.2.2.trans hx⟩
    obtain ⟨b, hb, hb'⟩ := hG.exists_between hx
    exact (eventually_ge_atTop (⟨b, hb, hb'.2⟩ : {b // b ∈ G ∩ Iio a})).mono
      fun i hi => hb'.1.trans_le (Subtype.coe_le_coe.2 hi)
  have zmodDef_48 := CoreArithmeticExtendNs4.tendsto_eq_lem_404 hanti
  have core_arithmetic_eq_lem_3242 : Tendsto (fun i : {b // b ∈ G ∩ Iio a} =>
      convexMeasureDef_34 (m i.1) (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) atTop (𝓝 0) :=
    (sub_self (val (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) ▸ zmodDef_48.sub_const _).congr
    fun i => by rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (iInf_le _ i)]
  obtain ⟨h_step_hyp_15638, h_step_hyp_26526⟩ := hd.convex_measure_le_of_tendsto_lem_4 (.of_forall fun i => ⟨(hm _ i.2.1).1, by
    linarith [convex_measure_le_lem_3268 hd (hm _ i.2.1), hd.has_deriv_abs_exists_lem (le_of_lt i.2.2)]⟩) core_arithmetic_eq_lem_3242
    ((tendsto_const_nhds (x := IsConvexMeasureLePred12 P d a)).add (hcoe.mul zmodDef_48))
  exact ⟨h_step_hyp_15638, fun U hU => by linarith [hd.convex_measure_exists_lem_164 a hU]⟩

theorem matrix_exists_of_card_lem : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧
    ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧ ∀ a, ConvexMeasureNs1010 P d a (s a) := by
  have hG := hd.abs_exists_lem_20
  have hex : ∀ b ∈ {a | ∃ S, ConvexMeasureNs1010 P d a S}, ∃ S, ConvexMeasureNs1010 P d b S := fun b hb => hb
  choose! m hm using hex
  obtain ⟨s, hs⟩ : ∃ s : ℝ → L, ∀ a, s a = ⨅ b ∈ {a | ∃ S, ConvexMeasureNs1010 P d a S} ∩ Iio a, m b :=
    ⟨_, fun _ => rfl⟩
  have hmax : ∀ a, ConvexMeasureNs1010 P d a (s a) := fun a => by rw [hs]; exact hd.convex_measure_mem_lem_146 hG hm a
  have hanti : Antitone s := by
    intro a a' h
    rw [hs, hs]
    exact le_iInf₂ fun b hb => iInf₂_le b ⟨hb.1, hb.2.trans_le h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨s, hanti, fun a => le_antisymm (le_iInf₂ fun b hb => hanti (le_of_lt hb)) ?_, ?_, ?_,
    hmax⟩
  · conv_rhs => rw [hs a]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    calc ⨅ b ∈ Iio a, s b ≤ s b := iInf₂_le b hba
      _ ≤ m c := by rw [hs b]; exact iInf₂_le c ⟨hc.1, hcb⟩
  · apply CoreArithmeticExtendNs4.convex_measure_le_lem_2720
    show val (⊤ : L) ≤ _
    refine sub_nonpos.1 (matrix_linear_le_lem_2264 (C := C - d ⊤) fun n => ?_)
    have h4 := mul_le_mul_of_nonneg_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_iSup s (-(n : ℝ)))) n.cast_nonneg
    linarith [(hmax (-n)).2 ⊤ hd.top_mem, hC _ (hmax (-n)).1]
  · apply CoreArithmeticExtendNs4.convex_measure_le_lem_4276
    refine matrix_linear_le_lem_2264 (C := C) fun n => ?_
    have h1 := (hmax n).2 ⊥ hd.bot_mem
    rw [hd.bot, CoreArithmeticExtendNs4.val_bot] at h1
    have h4 := mul_le_mul_of_nonneg_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (iInf_le s (n : ℝ))) n.cast_nonneg
    linarith [hC _ (hmax n).1]

end ConvexMeasureCutNs
end ConvexMeasureNs2080
end PlacedTensorLiouville
