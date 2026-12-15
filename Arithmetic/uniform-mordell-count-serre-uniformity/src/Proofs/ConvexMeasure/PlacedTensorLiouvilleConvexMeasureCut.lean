module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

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

theorem ConvexMeasureNs1010.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ} (h : a < a') {S S' : L}
    (hS : ConvexMeasureNs1010 P d a S) (hS' : ConvexMeasureNs1010 P d a' S') : S' ≤ S := by
  have h₁ := hS.2 _ (P.sup_mem hS'.1 hS.1)
  have h₂ := hS'.2 _ (P.inf_mem hS'.1 hS.1)
  have h₃ := sup _ hS'.1 _ hS.1
  have h₄ : val (S' ⊔ S) = val S' + val S - val (S' ⊓ S) := by linarith [matrix_linear_exists_of_matrix_lem_30 S' S]
  rw [h₄] at h₁
  refine convex_measure_le_lem_1886 (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  rw [rel]
  linarith

private theorem core_arithmetic_le_lem_6144 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  exact (h n).not_gt ((div_lt_iff₀ pos).1 hn)

namespace ConvexMeasureCutNs
variable (hd : ConvexMeasureCutNs P d)
include hd

theorem convex_measure_le_of_tendsto_lem_4 {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => convexMeasureDef_34 (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.ideal_exists_lem_88 T c fun ε hε => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ :=
    (hS.and ((lim.eventually_lt_const hε).and (hu.eventually_const_lt (sub_lt_self c hε)))).exists
  exact ⟨S i, h₁.1, h₂, h₃.trans_le h₁.2⟩

theorem convex_measure_eq_lem_24 (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * mass_2 L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h₁ : -a * val S ≤ |a| * val S := mul_le_mul_of_nonneg_right (neg_le_abs a) (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 S)
  have h₂ := mul_le_mul_of_nonneg_left (CoreArithmeticExtendNs4.convex_measure_le_lem_156 S) (abs_nonneg a)
  have h₃ := hC S hS
  dsimp only
  linarith

theorem convex_measure_exists_lem_164 (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ IsConvexMeasureLePred12 P d a :=
  le_csSup (hd.convex_measure_eq_lem_24 a) ⟨S, hS, rfl⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ P, IsConvexMeasureLePred12 P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_lt_csSup (s := (fun S => d S - a * val S) '' P)
    ⟨_, ⊥, hd.bot_mem, rfl⟩ (sub_lt_self (IsConvexMeasureLePred12 P d a) hε)
  exact ⟨S, hS, h⟩

theorem has_deriv_abs_exists_lem : Antitone (IsConvexMeasureLePred12 P d) := fun a b h =>
  csSup_le ⟨_, ⊥, hd.bot_mem, rfl⟩ <| by
    rintro _ ⟨S, hS, rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 S)) _).trans (hd.convex_measure_exists_lem_164 a hS)

theorem abs_exists_of_has_deriv_lem {a r : ℝ} (h : HasDerivAt (IsConvexMeasureLePred12 P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, IsConvexMeasureLePred12 P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  have small := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hη)
  obtain ⟨t₂, ht₂, ht⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨t, pos, lt⟩ : ∃ t > 0, t < t₂ := ⟨t₂ / 2, half_pos ht₂, half_lt_self ht₂⟩
  have up := ht (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos pos])
  have down := ht (y := -t) (by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos pos])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at up down
  rw [abs_of_pos pos] at up
  rw [abs_neg t, abs_of_pos pos] at down
  refine ⟨η / 2 * t, by positivity, fun S hS sum_ne_zero_of_abs_lem => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd.convex_measure_exists_lem_164 (a + t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (IsConvexMeasureLePred12 P d (a + t) - IsConvexMeasureLePred12 P d a - t * -r)]
  · have := hd.convex_measure_exists_lem_164 (a + -t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (IsConvexMeasureLePred12 P d (a + -t) - IsConvexMeasureLePred12 P d a - -t * -r)]

theorem convex_measure_le_lem_2732 {a : ℝ} (h : DifferentiableAt ℝ (IsConvexMeasureLePred12 P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, IsConvexMeasureLePred12 P d a - ε < d S - a * val S → IsConvexMeasureLePred12 P d a - ε < d T - a * val T →
      convexMeasureDef_34 S T < η := by
  obtain ⟨ε, hε, sum_ne_zero_of_abs_lem⟩ := hd.abs_exists_of_has_deriv_lem (a := a) (r := -deriv (IsConvexMeasureLePred12 P d) a) (by simpa using h.hasDerivAt)
    (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT h₁ h₂ => ?_⟩
  have h₃ := hd.sup S hS T hT
  have h₄ : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by rw [← mul_add, matrix_linear_exists_of_matrix_lem_30, mul_add]
  have h₅ := hd.convex_measure_exists_lem_164 a (P.sup_mem hS hT)
  have h₆ := hd.convex_measure_exists_lem_164 a (P.inf_mem hS hT)
  have h₇ := abs_le.1 (sum_ne_zero_of_abs_lem _ (P.sup_mem hS hT) (by linarith))
  have h₈ := abs_le.1 (sum_ne_zero_of_abs_lem _ (P.inf_mem hS hT) (by linarith))
  rw [convexMeasureDef_34]
  linarith [h₇.2, h₈.1]

theorem convex_measure_exists_of_diff_lem {a : ℝ} (h : DifferentiableAt ℝ (IsConvexMeasureLePred12 P d) a) : ∃ S, ConvexMeasureNs1010 P d a S := by
  choose S hS sum_ne_zero_of_abs_lem using fun n : ℕ => hd.polynomial_rings_prop_of_mvpoly_poly_lem_470 a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have h_eq_hyp_2788 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨T, hT⟩ := tendsto_eq_lem_416 S fun η hη => by
    obtain ⟨ε, hε, close⟩ := hd.convex_measure_le_lem_2732 h hη
    obtain ⟨k, hk⟩ := eventually_atTop.1 (h_eq_hyp_2788.eventually_lt_const hε)
    exact ⟨k, fun m hm n hn => close _ (hS m) _ (hS n) (by linarith [sum_ne_zero_of_abs_lem m, hk m hm])
      (by linarith [sum_ne_zero_of_abs_lem n, hk n hn])⟩
  have h_tendsto_hyp_90 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => abs_le_lem_772 _ _) hT)
  have := hd.convex_measure_le_of_tendsto_lem_4 (u := fun n : ℕ => IsConvexMeasureLePred12 P d a - 1 / (n + 1) + a * val (S n))
    (.of_forall fun n => ⟨hS n, by linarith [sum_ne_zero_of_abs_lem n]⟩) hT ((h_eq_hyp_2788.const_sub _).add (h_tendsto_hyp_90.const_mul a))
  exact ⟨T, this.1, fun U hU => by linarith [hd.convex_measure_exists_lem_164 a hU, this.2]⟩

theorem abs_exists_lem_20 : Dense {a | ∃ S, ConvexMeasureNs1010 P d a S} := by
  refine (Measure.dense_of_ae (μ := volume) ?_)
  filter_upwards [hd.has_deriv_abs_exists_lem.neg.ae_differentiableAt] with a ha
  exact hd.convex_measure_exists_of_diff_lem (differentiableAt_neg_iff.1 ha)

theorem convex_measure_mem_lem_146 {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, ConvexMeasureNs1010 P d b (m b)) (a : ℝ) :
    ConvexMeasureNs1010 P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have anti : ∀ b ∈ G, ∀ c ∈ G, b ≤ c → m c ≤ m b := fun b hb c hc h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hm b hb).le hd.sup l (hm c hc)
  have ne : (𝓝[G ∩ Iio a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal ?_ isClosed_closure
      (show a ∈ closure (Iio a) by simp))
    rw [inter_comm]
    exact hG.open_subset_closure_inter isOpen_Iio
  have : Nonempty (G ∩ Iio a :) := (ne.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  have dir : Directed (· ≥ ·) fun b : (G ∩ Iio a :) => m b := fun b c =>
    ⟨max b c, anti _ b.2.1 _ (max b c).2.1 (le_max_left b c), anti _ c.2.1 _ (max b c).2.1 (le_max_right b c)⟩
  have cont_mem_lem_26 := CoreArithmeticExtendNs4.convex_measure_eq_lem_1810 dir
  rw [iInf_subtype''] at cont_mem_lem_26
  generalize hT : ⨅ b ∈ G ∩ Iio a, m b = T at cont_mem_lem_26 ⊢
  have le : ∀ b ∈ G ∩ Iio a, T ≤ m b := fun b hb => hT ▸ iInf₂_le b hb
  have h_tendsto_hyp_90 : Tendsto (fun b => val (m b)) (𝓝[G ∩ Iio a] a) (𝓝 (val T)) := by
    refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b hb =>
      hc.trans_le (convex_measure_le_lem_2072 (le b hb)), fun c hc => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := cont_mem_lem_26.exists_between hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b.2.2)] with b' h₁ h₂
    exact (convex_measure_le_lem_2072 (anti _ b.2.1 _ h₁.1 (le_of_lt h₂))).trans_lt hb
  have h_tendsto_hyp_22 : Tendsto (fun b => convexMeasureDef_34 (m b) T) (𝓝[G ∩ Iio a] a) (𝓝 0) := by
    refine (sub_self (val T) ▸ h_tendsto_hyp_90.sub_const (val T)).congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
    exact (convex_measure_eq_lem_1834 (le b hb)).symm.trans (convex_measure_le_lem_2826 _ _)
  have h_tendsto_hyp_18 : Tendsto (fun b => b) (𝓝[G ∩ Iio a] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ S ∈ P, T ∈ P ∧ d S - a * val S + a * val T ≤ d T := fun S hS =>
    hd.convex_measure_le_of_tendsto_lem_4 (u := fun b => d S - b * val S + b * val (m b))
      (eventually_nhdsWithin_of_forall fun b hb => ⟨(hm b hb.1).1, by linarith [(hm b hb.1).2 S hS]⟩) h_tendsto_hyp_22
      (((h_tendsto_hyp_18.mul_const _).const_sub _).add (h_tendsto_hyp_18.mul h_tendsto_hyp_90))
  exact ⟨(key ⊥ hd.bot_mem).1, fun S hS => by linarith [(key S hS).2]⟩

theorem matrix_exists_of_card_lem : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧ ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧
    ∀ a, ConvexMeasureNs1010 P d a (s a) := by
  have hG := hd.abs_exists_lem_20
  generalize hG' : {a | ∃ S, ConvexMeasureNs1010 P d a S} = G at hG
  have ex : ∀ a ∈ G, ∃ S, ConvexMeasureNs1010 P d a S := fun a ha => by rwa [← hG'] at ha
  choose! m hm using ex
  have max := hd.convex_measure_mem_lem_146 hG hm
  have anti : Antitone fun a => ⨅ b ∈ G ∩ Iio a, m b := fun a a' h =>
    biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨_, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun c hc => ?_),
    CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ?_, CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ?_, max⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between (show c < a from hc.2)
    exact iInf₂_le_of_le b hba (iInf₂_le c ⟨hc.1, hcb⟩)
  · refine sub_nonpos.1 (core_arithmetic_le_lem_6144 (C := C - d ⊤) fun n => ?_)
    have h₁ := (max (-n)).2 ⊤ hd.top_mem
    have h₂ := mul_le_mul_of_nonneg_left (convex_measure_le_lem_2072 (le_iSup (fun a => ⨅ b ∈ G ∩ Iio a, m b) (-n))) n.cast_nonneg
    rw [mass_2]
    linarith [hC _ (max (-n)).1]
  · refine core_arithmetic_le_lem_6144 (C := C) fun n => ?_
    have h₁ := (max n).2 ⊥ hd.bot_mem
    have h₂ := mul_le_mul_of_nonneg_left (convex_measure_le_lem_2072 (iInf_le (fun a => ⨅ b ∈ G ∩ Iio a, m b) n)) n.cast_nonneg
    rw [hd.bot, CoreArithmeticExtendNs4.val_bot] at h₁
    linarith [hC _ (max n).1]

end ConvexMeasureCutNs
end ConvexMeasureNs2080
end PlacedTensorLiouville
