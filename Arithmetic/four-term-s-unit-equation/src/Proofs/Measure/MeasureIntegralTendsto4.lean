module

public import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem AuxNs1460.aux_lem_250 {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : AuxNs1460 φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem of_nnreal_lem_289 (t : ℝ≥0) : AuxNs1460 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem eq_of_nnreal_lem_367 (x V : aux_sym_6440 L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [aux_sym_7494, aux_sym_7494 x, aux_sym_7494 x, eq_of_nnreal_lem_81 t (of_nnreal_lem_289 t), eq_of_nnreal_lem_81 s (of_nnreal_lem_289 s),
    aux_eq_lem_9626 _ _ _ _ (e ▸ of_nnreal_lem_289 (s + t)), eq_of_nnreal_lem_81 (s + t) (of_nnreal_lem_289 _)]
  simp only [e]

theorem dist_le_of_nnreal_lem_76 {φ : ℝ → ℝ} (hφ : AuxNs1460 φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : aux_sym_6440 L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : AuxNs1460 fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.aux_sym_1741
    obtain ⟨C', hC'⟩ := (of_nnreal_lem_289 K).aux_sym_1741
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : aux_sym_6440 L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [aux_sym_7494 z (comp φ hφ V), aux_eq_lem_9626 _ _ _ _ (e ▸ of_nnreal_lem_289 K), aux_sym_7494 z,
      eq_of_nnreal_lem_81 K (of_nnreal_lem_289 K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using dist_lem_19 (comp _ hρ V) _ (comp _ hρ V) _

def aux_sym_3831 (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def aux_sym_10216 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem aux_lem_17639 : Monotone (aux_sym_3831 s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem aux_le_lem_6834 (a : ℝ) : |aux_sym_3831 s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem aux_lem_10757 : AuxNs1460 (aux_sym_3831 s ρ) := .aux_lem_250 (aux_lem_17639 s ρ) (aux_le_lem_6834 s ρ)

theorem aux_le_lem_843 {g a : ℝ} (hg : g ∈ s) (h : a < g) : aux_sym_3831 s ρ a + ρ ≤ aux_sym_3831 s ρ g := by
  classical
  rw [aux_sym_3831, aux_sym_3831, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := aux_lem_17639 (s.erase g) ρ h.le
  simp only [aux_sym_3831] at this
  linarith

theorem card_le_lem_410 (n : ℕ) (a : ℝ) : |aux_sym_10216 s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem aux_lem_30852 (n : ℕ) : AuxNs1460 (aux_sym_10216 s ρ n) :=
  .aux_lem_250 (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (card_le_lem_410 s ρ n)

theorem nnreal_card_mono_lem (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - aux_sym_10216 s ρ n a := by
  intro a b h
  have aux_sym_10165 : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : aux_sym_10216 s ρ n b - aux_sym_10216 s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [aux_sym_10216, aux_sym_10216, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((aux_sym_10165 _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem tendsto_nhds_lem_181 (a : ℝ) : Tendsto (fun n => aux_sym_10216 s ρ n a) atTop (𝓝 (aux_sym_3831 s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tendsto_nhds_lem_235 (V : aux_sym_6440 L) :
    Tendsto (fun n => comp _ (aux_lem_30852 s ρ n) V) atTop (𝓝 (comp _ (aux_lem_10757 s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (aux_sym_10216 s ρ n a - aux_sym_3831 s ρ a) ^ 2 ∂V.aux_decl_3) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.aux_decl_3)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((aux_lem_30852 s ρ n).mono.measurable.sub (aux_lem_17639 s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [card_le_lem_410 s ρ n a, aux_le_lem_6834 s ρ a])) 2
    · simpa using ((tendsto_nhds_lem_181 s ρ a).sub_const (aux_sym_3831 s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← integral_dist_eq_lem_7 _ _ (aux_lem_30852 s ρ _) (aux_lem_10757 s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.tendsto_nhds_lem_26 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((continuous_lem_69.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem dist_nnreal_le_lem_25 (V x y : aux_sym_6440 L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (aux_lem_10757 s ρ) V) (y ⊞₂ comp _ (aux_lem_10757 s ρ) V) := by
  refine ge_of_tendsto' (((tendsto_nhds_lem_235 s ρ V).tendsto_nhds_lem_26 x).dist ((tendsto_nhds_lem_235 s ρ V).tendsto_nhds_lem_26 y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (dist_le_of_nnreal_lem_76 _ (nnreal_card_mono_lem s ρ n) V x y)

theorem aux_le_lem_9255 {φ : ℝ → ℝ} (hφ : AuxNs1460 φ) (V : aux_sym_6440 L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem aux_le_lem_4085 {φ : ℝ → ℝ} (hφ : AuxNs1460 φ) (V : aux_sym_6440 L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem aux_le_lem_10670 {φ : ℝ → ℝ} (hφ : AuxNs1460 φ) (V : aux_sym_6440 L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (aux_le_lem_9255 hφ V g).trans ((comp φ hφ V).anti h))
    fun h => aux_le_lem_4085 hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem aux_le_lem_10506 {x Z : aux_sym_6440 L} {A α β : ℝ} (hx : AuxNs381 x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (aux_sym_10411 : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((aux_le_lem_6193 x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [aux_lem_27740]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem le_of_nnreal_lem_152 {x : aux_sym_6440 L} {A : ℝ≥0} (hx : AuxNs381 x A) (V : aux_sym_6440 L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (aux_lem_10757 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (aux_lem_10757 s (2 * A)) V).step t ≤ V.step g := by
  refine aux_le_lem_10506 hx (α := aux_sym_3831 s (2 * A) g - 2 * A) (aux_le_lem_9255 _ V g)
    (fun a ha => aux_le_lem_4085 _ V fun b hb => ?_) (by simp) t
  have := aux_le_lem_843 s (2 * A) hg hb
  push_cast at this
  linarith
end aux_sym_6440

end aux_sym_4249
