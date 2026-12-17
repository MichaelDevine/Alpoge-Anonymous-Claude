module

public import Proofs.Measure.MeasureIntegrableTendstoDefs

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4732
open AuxStruct315 aux_sym_7861

variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_1422 (c : ℝ) : AuxNs639 (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  refine of_eventually_filter_lem_35 (fun a b h => ?_) (of_eventually_nhds_lem_2 fun a => ?_) ?_ ?_
  · by_cases hb : b ≤ c
    · simp [h.trans hb]
    · simp [hb]
  · filter_upwards [eventually_nhds_iff_lem_2 a c] with b hb
    simp [hb]
  · filter_upwards [eventually_gt_atTop c] with a ha
    simp [ha.not_ge]
  · filter_upwards [eventually_ge_atTop (-c)] with a ha
    simp [neg_le.1 ha]

theorem aux_le_lem_9072 (S : L) : AuxNs639 fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  refine of_eventually_filter_lem_35 (fun a b h => ?_) (of_eventually_nhds_lem_2 fun a => ?_) ?_ ?_
  · by_cases ha : a ≤ 0
    · simp [ha]
    · have hb : ¬ b ≤ 0 := fun hb => ha (h.trans hb)
      by_cases hb₁ : b ≤ 1
      · simp [ha, hb, hb₁, h.trans hb₁]
      · simp [hb, hb₁]
  · filter_upwards [eventually_nhds_iff_lem_2 a 0, eventually_nhds_iff_lem_2 a 1] with b hb₀ hb₁
    simp [hb₀, hb₁]
  · filter_upwards [eventually_gt_atTop 1] with a ha
    simp [ha.not_ge, (one_pos.trans ha).not_ge]
  · filter_upwards [eventually_ge_atTop 0] with a ha
    simp [ha]

theorem aux_lem_26730 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    AuxNs639 fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := by
  refine of_eventually_filter_lem_35 (fun a b hab => ?_) (of_eventually_nhds_lem_2 fun a => ?_) ?_ ?_
  · exact iSup₂_mono fun i _ => iSup_const_mono hab.trans
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_nhds_iff_lem_2 a (β i)] with b hb
    exact iSup₂_mono fun i hi => iSup_const_mono (hb i hi).1
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_gt_atTop (β i)] with a ha
    exact iSup₂_eq_bot.2 fun i hi => iSup_neg (ha i hi).not_ge
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_ge_atTop (-β i)] with a ha
    rw [← h]
    exact iSup_congr fun i => iSup_congr fun hi => iSup_pos (neg_le.1 (ha i hi))

theorem aux_lem_13640 (x : aux_sym_6440 L) (c : ℝ) : AuxNs639 fun a => x.step (a - c) := by
  refine of_eventually_filter_lem_30 x (fun a b h => sub_le_sub_right h c) (fun a b hb => ⟨b + c, by linarith, by simp⟩)
    two_pos ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * c)] with a ha
    linarith
  · filter_upwards [eventually_ge_atTop (-(2 * c))] with a ha
    linarith

theorem aux_lem_6839 (x : aux_sym_6440 L) {t : ℝ} (ht : 0 < t) : AuxNs639 fun a => x.step (a / t) :=
  of_eventually_filter_lem_30 x (fun _ _ h => div_le_div_of_nonneg_right h ht.le)
    (fun _ b hb => ⟨b * t, (lt_div_iff₀ ht).1 hb, by rw [mul_div_cancel_right₀ _ ht.ne']⟩) ht
    (.of_forall fun _ => le_rfl) (.of_forall fun a => (neg_div t a).le)

theorem aux_lem_31496 {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (x : aux_sym_6440 L) :
    AuxNs639 fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) := by
  have up (a : ℝ) : a ≤ θ + δ * ⌈(a - θ) / δ⌉ := by
    have := (div_le_iff₀' hδ).1 (Int.le_ceil ((a - θ) / δ))
    linarith
  have down (a : ℝ) : θ + δ * ⌈(a - θ) / δ⌉ < a + δ := by
    have := (lt_div_iff₀' hδ).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one ((a - θ) / δ)))
    linarith
  refine of_eventually_filter_lem_30 x (fun a b h => ?_) (fun a b _ => ?_) two_pos ?_ ?_
  · gcongr
  · obtain ⟨c, hc, hca⟩ := exists_between (sub_lt_iff_lt_add.2 (down a))
    have : ⌈(a - θ) / δ⌉ - 1 < ⌈(c - θ) / δ⌉ := by
      rw [Int.lt_ceil, lt_div_iff₀' hδ]
      push_cast
      linarith
    have : (⌈(a - θ) / δ⌉ : ℝ) ≤ ⌈(c - θ) / δ⌉ := by exact_mod_cast Int.sub_one_lt_iff.1 this
    exact ⟨c, hca, by nlinarith⟩
  · filter_upwards [eventually_ge_atTop 0] with a ha
    linarith [up a]
  · filter_upwards [eventually_ge_atTop (2 * δ)] with a ha
    linarith [down (-a)]

theorem aux_lem_31309 {L' : Type*} [aux_sym_7861 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (aux_sym_6589 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : aux_sym_6440 L) :
    AuxNs639 fun a => f (x.step a) := by
  refine of_eventually_filter_lem_43 (hf.comp_antitone x.anti) (fun a => ?_) ((aux_lem_2541 x).aux_lem_188 C)
    ((aux_lem_25181 x).aux_lem_188 C) (.of_forall fun a => ?_) (.of_forall fun a => ?_)
  · rw [i_inf_eq_lem_17 x a, i_inf_eq_lem_5 hf aux_sym_6589 (aux_lem_24208 x a), iInf_subtype']
  · simpa only [hb, val_bot, sub_zero] using aux_sym_6589 (x.step a) ⊥ bot_le
  · simpa only [ht, aux_sym_127] using aux_sym_6589 ⊤ (x.step (-a)) le_top

theorem aux_lem_5159 (x y : aux_sym_6440 L) : AuxNs639 fun a => x.step a ⊔ y.step a := by
  refine of_eventually_filter_lem_43 (x.anti.sup y.anti) (fun a => ?_) ((aux_lem_2541 x).add (aux_lem_2541 y)) (aux_lem_25181 x)
    (.of_forall fun a => ?_) (.of_forall fun a => sub_le_sub_left (aux_sym_5520 le_sup_left) _)
  · rw [i_inf_eq_lem_17 y a, i_inf_eq_lem_11 (aux_lem_24208 y a)]
    refine le_iInf fun c => ?_
    rw [sup_comm (x.step a), i_inf_eq_lem_17 x a, i_inf_eq_lem_11 (aux_lem_24208 x a)]
    refine le_iInf fun b => iInf₂_le_of_le (max b.1 c.1) (max_lt b.2 c.2) ?_
    rw [sup_comm (y.step c)]
    exact sup_le_sup (x.anti (le_max_left _ _)) (y.anti (le_max_right _ _))
  · linarith [aux_sym_4634 (x.step a) (y.step a), aux_sym_10201 (x.step a ⊓ y.step a)]

theorem aux_lem_9909 (x y : aux_sym_6440 L) : AuxNs639 fun a => x.step a ⊓ y.step a := by
  refine of_eventually_filter_lem_43 (x.anti.inf y.anti) (fun a => ?_) (aux_lem_2541 x) ((aux_lem_25181 x).add (aux_lem_25181 y))
    (.of_forall fun a => aux_sym_5520 inf_le_left) (.of_forall fun a => ?_)
  · exact le_inf (aux_lem_27545 x fun b hb => iInf₂_le_of_le b hb inf_le_left)
      (aux_lem_27545 y fun b hb => iInf₂_le_of_le b hb inf_le_right)
  · linarith [aux_sym_4634 (x.step (-a)) (y.step (-a)), aux_sym_630 (x.step (-a) ⊔ y.step (-a))]

theorem aux_le_lem_399 (A : ℝ) (x : aux_sym_6440 L) :
    AuxNs639 fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := by
  convert aux_lem_5159 (.aux_decl_157 _ (aux_le_lem_1422 (-A))) (.aux_decl_157 _ (aux_lem_9909 x (.aux_decl_157 _ (aux_le_lem_1422 A)))) using 2 with a
  dsimp only
  split_ifs <;> simp

theorem i_inf_i_sup_mem_lem (x y : aux_sym_6440 L) :
    AuxNs639 fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  refine of_eventually_filter_lem_38 (fun a b h => biInf_mono fun c hc => lt_of_lt_of_le hc h) (fun c => ?_)
    (.aux_decl_157 _ (aux_lem_5159 x y)) (.aux_decl_157 _ (aux_lem_9909 x y)) four_pos ?_ ?_
  · refine le_iInf₂ fun c' hc' => ?_
    obtain ⟨b, hb, hbc⟩ := exists_between (mem_Iio.1 hc')
    exact iInf₂_le_of_le b hbc (iInf₂_le c' hb)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine iInf₂_le_of_le (c / 2) (half_lt_self hc) (iSup_le fun a => ?_)
    rcases le_total a (c / 4) with h | h
    · exact inf_le_right.trans ((y.anti (by linarith)).trans le_sup_right)
    · exact inf_le_left.trans ((x.anti h).trans le_sup_left)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(c / 4)) (inf_le_inf_left _ (y.anti ?_))
    linarith [mem_Iio.1 hc']

theorem i_sup_le_lem_3 {φ : ℝ → ℝ} (mono : Monotone φ) (x : aux_sym_6440 L) :
    iInfDef_6 fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  intro a
  have below {b : ℝ} (hb : φ b < a) :
      ⨅ c ∈ Iio a, ⨆ b' ∈ {b' | c ≤ φ b'}, x.step b' ≤ ⨆ b' ∈ Ioi b, x.step b' := by
    obtain ⟨c, hc, hca⟩ := exists_between hb
    exact iInf₂_le_of_le c hca (biSup_mono fun b' hb' => mono.reflect_lt (hc.trans_le hb'))
  have h_step_36613 {b : ℝ} (hb : φ b < a) : ⨅ c ∈ Iio a, ⨆ b' ∈ {b' | c ≤ φ b'}, x.step b' ≤ x.step b :=
    (below hb).trans (iSup₂_le fun _ h => x.anti (le_of_lt h))
  rcases {b | a ≤ φ b}.eq_empty_or_nonempty with emp | ne
  · refine le_trans ?_ bot_le
    rw [← x.bot]
    exact le_iInf fun b => h_step_36613 (not_le.1 (eq_empty_iff_forall_notMem.1 emp b))
  by_cases bdd : BddBelow {b | a ≤ φ b}
  · have aux_sym_7911 := isGLB_csInf ne bdd
    rcases le_or_gt a (φ (sInf {b | a ≤ φ b})) with h | h
    · refine le_iSup₂_of_le _ h (aux_lem_27545 x fun b hb => h_step_36613 (not_le.1 fun hab => hb.not_ge (aux_sym_7911.1 hab)))
    · refine (below h).trans (biSup_mono fun b hb => ?_)
      obtain ⟨c, hc, hcb⟩ := (isGLB_lt_iff aux_sym_7911).1 hb
      exact le_trans hc (mono hcb.le)
  · refine le_top.trans ?_
    rw [← x.top]
    refine iSup_le fun b => ?_
    obtain ⟨c, hc, hcb⟩ := not_bddBelow_iff.1 bdd b
    exact le_iSup₂_of_le c hc (x.anti hcb.le)

theorem aux_le_lem_8803 {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (aux_sym_1741 : ∀ a, |φ a| ≤ C * (1 + |a|)) (x : aux_sym_6440 L) :
    AuxNs639 fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (aux_sym_1741 0)
  have hk : 0 < 2 * C + 1 := by linarith
  have small : ∀ᶠ a in atTop, |φ (a / (2 * C + 1))| < a ∧ |φ (-(a / (2 * C + 1)))| < a := by
    filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    have pos : 0 ≤ a / (2 * C + 1) := div_nonneg (by linarith) hk.le
    have aux_sym_8482 : C * (1 + a / (2 * C + 1)) < a := by
      have : (2 * C + 1) * (a / (2 * C + 1)) = a := mul_div_cancel₀ a hk.ne'
      linarith
    refine ⟨(aux_sym_1741 _).trans_lt ?_, (aux_sym_1741 _).trans_lt ?_⟩
    · rwa [abs_of_nonneg pos]
    · rwa [abs_neg, abs_of_nonneg pos]
  refine of_eventually_filter_lem_38 (fun a b h => biSup_mono fun c hc => h.trans hc) (i_sup_le_lem_3 mono x) x x hk ?_ ?_
  · filter_upwards [small] with a ha
    exact iSup₂_le fun b hb => x.anti (mono.reflect_lt ((abs_lt.1 ha.1).2.trans_le hb)).le
  · filter_upwards [small] with a ha
    exact le_iSup₂_of_le _ (abs_lt.1 ha.2).1.le le_rfl

end aux_sym_4249.AuxNs4732
