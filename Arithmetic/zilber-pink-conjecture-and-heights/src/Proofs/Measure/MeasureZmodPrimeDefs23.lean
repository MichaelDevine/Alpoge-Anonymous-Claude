module

public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)

structure AuxNs3685 (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  aux_sym_10973 : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}

theorem aux_eq_lem_5208 (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  simp [hom, Real.coe_toNNReal _ hμ]

theorem nnreal_eq_lem_20 (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal _ hμ]

theorem indicator_eq_of_nnreal_lem (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_div_cancel_right₀, mul_comm]

namespace AuxNs3685

variable (h : AuxNs3685 k f)

include h

theorem continuous_lem_6 : Continuous f := (LipschitzWith.of_dist_le_mul fun ω ω' => by
    simpa only [NNReal.dist_eq] using h.aux_sym_10973 ω ω').continuous

theorem aux_eq_zero_lem_5 (h0 : γ μ = 0) : hom f γ μ = 0 := by
  simp [hom, h0, h.zero]

theorem aux_le_lem_10461 (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [aux_eq_lem_5208 hμ.le, aux_eq_lem_5208 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have := h.aux_sym_10973 (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  rw [nnreal_eq_lem_20 hμ.le, nnreal_eq_lem_20 hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at this
  exact (mul_le_mul_of_nonneg_left this hμ.le).trans_eq (by field_simp)

private theorem aux_le_lem_10580 (γ : ℝ → ℝ≥0) (μ : ℝ) : hom f γ μ ≤ k * γ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hom, Real.toNNReal_of_nonpos hμ]
  simpa [h.aux_eq_zero_lem_5 (γ := 0) rfl, ← NNReal.coe_le_coe] using h.aux_le_lem_10461 (γ' := 0) hμ

omit [Fact p.Prime] in
theorem aux_lem_16368 (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    (h.continuous_lem_6.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (aux_le_lem_10580 h γ μ).trans (by gcongr; exact hC ⟨μ, hμ, rfl⟩)

theorem aux_eq_lem_13212 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem indicator_eq_lem_5 (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]

end AuxNs3685

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def aux_sym_363 (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - aux_sym_10664 N ω) / 2

open Classical in
def aux_sym_10411 (ω : ℝ≥0) : ℝ≥0 := if aux_decl_26 N ω s = t then aux_sym_10664 N ω else 0

theorem card_le_of_nnreal_lem_9 (ω : ℝ≥0) : aux_sym_10664 N ω ≤ N.card * ω := by
  simpa using sum_le_lem_209 N (fun _ => ω)

theorem aux_eq_zero_lem_1140 : aux_sym_10664 N 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using card_le_of_nnreal_lem_9 N 0)

theorem card_le_of_nnreal_lem_13 (ω ω' : ℝ≥0) : |(aux_sym_10664 N ω : ℝ) - aux_sym_10664 N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using sum_le_lem_360 N (fun _ => ω) (fun _ => ω')

theorem card_eq_of_nnreal_lem_3 (ω : ℝ≥0) : (aux_sym_363 N ω : ℝ) = (N.card * ω - aux_sym_10664 N ω) / 2 := by
  rw [aux_sym_363, NNReal.coe_div, NNReal.coe_sub (card_le_of_nnreal_lem_9 N ω)]; push_cast; ring

theorem card_lem_38 : AuxNs3685 N.card (aux_sym_363 N) := by
  refine ⟨by rw [← NNReal.coe_eq_zero, card_eq_of_nnreal_lem_3, aux_eq_zero_lem_1140]; simp, fun ω ω' => ?_⟩
  rw [card_eq_of_nnreal_lem_3, card_eq_of_nnreal_lem_3, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (card_le_of_nnreal_lem_13 N ω ω')
  have hc : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) hc,
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) hc]

theorem card_le_of_nnreal_lem_12 {ω ω' : ℝ≥0} (h : aux_decl_26 N ω s ≠ aux_decl_26 N ω' s) :
    (aux_sym_10664 N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hl := abs_le.mp (card_le_of_nnreal_lem_13 N ω ω')
  rcases aux_sym_5000 N _ _ (fun e => h (congrFun e s)) with h0 | h0
  · rcases min_eq_iff.mp h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [show aux_sym_10664 N ω = 0 from h0, NNReal.coe_zero]; positivity
    · rw [show aux_sym_10664 N ω' = 0 from h0, NNReal.coe_zero] at hl; linarith [hl.2]
  · simp only [Finset.sum_const, nsmul_eq_mul] at h0
    change (aux_sym_10664 N ω : ℝ) + aux_sym_10664 N ω' ≤ _ at h0
    linarith [(aux_sym_10664 N ω').coe_nonneg]

theorem card_lem_41 : AuxNs3685 N.card (aux_sym_10411 N s t) := by
  refine ⟨by simp [aux_sym_10411, aux_eq_zero_lem_1140], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold aux_sym_10411
  split_ifs with h h' h'
  · exact card_le_of_nnreal_lem_13 N ω ω'
  · simpa using card_le_of_nnreal_lem_12 N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using card_le_of_nnreal_lem_12 N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp; positivity

theorem aux_ne_zero_lem_296 (h : hom (aux_sym_10411 N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ aux_decl_26 N (γ μ / μ.toNNReal) s = t := by
  unfold hom aux_sym_10411 at h
  exact ⟨fun h0 => h (by simp [h0, aux_eq_zero_lem_1140]), by_contra fun ht => h (by simp [ht])⟩

theorem eq_zero_of_nnreal_lem_26 {ω : ℝ≥0} (h : 0 < aux_sym_10664 N ω → aux_decl_26 N ω s = t) :
    aux_sym_10411 N s t ω = aux_sym_10664 N ω ∧ ∀ u, u ≠ t → aux_sym_10411 N s u ω = 0 := by
  rcases eq_zero_or_pos (aux_sym_10664 N ω) with h0 | hpos
  · simp [aux_sym_10411, h0]
  · exact ⟨by simp [aux_sym_10411, h hpos], fun u hu => by simp [aux_sym_10411, h hpos, hu.symm]⟩

theorem card_indicator_ne_zero_lem (hμ : 1 ≤ μ)
    (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (aux_sym_363 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (aux_sym_10411 N s u) γ μ = 0) ∧
      hom (aux_sym_363 N) γ μ + hom (aux_sym_10411 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  rcases h with h0 | ⟨h1, h2⟩
  · simp [h0, hom, aux_sym_363, aux_sym_10411, aux_eq_zero_lem_1140]
  set ω := γ μ / μ.toNNReal with hω
  have h_step_30796 : (ω : ℝ) = γ μ / μ := nnreal_eq_lem_20 hμ0 _
  have hμp : (0 : ℝ) < μ := by linarith
  obtain ⟨hd, hφ⟩ := card_lt_lem_24 N ω
    (by rw [h_step_30796, mul_div_assoc', le_div_iff₀ hμp]; linarith)
    (by rw [← NNReal.coe_le_coe, h_step_30796, NNReal.coe_one, div_le_one hμp]; exact h2)
  obtain ⟨hgs, hgu⟩ := eq_zero_of_nnreal_lem_26 N s s (ω := ω) fun hp => congrFun (hφ hp) s
  have hγ : γ μ ≠ 0 := fun h0 => by rw [h0, NNReal.coe_zero, mul_zero] at h1; linarith
  have hB : (hom (aux_sym_363 N) γ μ : ℝ) = μ := by rw [aux_eq_lem_5208 hμ0, ← hω, card_eq_of_nnreal_lem_3, hd]; ring
  refine ⟨NNReal.coe_injective (by simp [hγ, hB, Real.coe_toNNReal _ hμ0]),
    fun u hu => by simp [hom, ← hω, hgu u hu], ?_⟩
  have hle : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hμ0]; push_cast; linarith
  apply NNReal.coe_injective
  rw [NNReal.coe_add, hB, aux_eq_lem_5208 hμ0, ← hω, hgs, hd, NNReal.coe_sub hle,
    Real.coe_toNNReal _ hμ0, h_step_30796]
  push_cast
  field_simp
  ring

section Three

variable (hp : 7 ≤ p)

include hp

theorem zmod_ne_lem_4 {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem card_eq_lem_58 : (aux_sym_1150 p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) :
      (a : ZMod p) ≠ b := zmod_ne_lem_4 hp hab ha hb
  rw [aux_sym_1150, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by simpa using h 2 3, rfl⟩

theorem zmod_ne_lem_5 : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun h =>
  zmod_ne_lem_4 hp (a := 6) (b := 2) (by decide) (by decide) (by decide)
    (by exact_mod_cast OnePoint.coe_injective h)

theorem zmod_eq_zero_of_nnreal_lem_2 (ω : ℝ≥0) :
    aux_sym_10411 (aux_sym_1150 p) (6 : ZMod p) (6 : ZMod p) ω + aux_sym_10411 (aux_sym_1150 p) (6 : ZMod p) (2 : ZMod p) ω =
            aux_sym_10664 (aux_sym_1150 p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        aux_sym_10411 (aux_sym_1150 p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (aux_sym_10664 (aux_sym_1150 p) ω) with h0 | hpos
  · simp [aux_sym_10411, h0]
  rcases aux_sym_3507 ω hp hpos with aux_sym_10106 | h2
  · obtain ⟨ht, hu⟩ := eq_zero_of_nnreal_lem_26 _ _ _ fun _ => aux_sym_10106
    exact ⟨by rw [ht, hu _ (Ne.symm (zmod_ne_lem_5 hp)), add_zero], fun u h_step_51393 _ => hu u h_step_51393⟩
  · obtain ⟨ht, hu⟩ := eq_zero_of_nnreal_lem_26 _ _ _ fun _ => h2
    exact ⟨by rw [ht, hu _ (zmod_ne_lem_5 hp), zero_add], fun u _ hu2 => hu u hu2⟩

theorem aux_sym_6851 {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ aux_decl_26 (aux_sym_1150 p) ω s = s := by
  have hc := card_eq_lem_58 hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := card_lt_lem_24 (aux_sym_1150 p) ω (by rw [hc]; push_cast; linarith) hω
    norm_num [hc] at hd
    have h_step_22505 : (ω : ℝ) ≤ 1 := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := lt_of_card_lem_3 (aux_sym_1150 p) ω hc hω
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    have h_step_22505 : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩

theorem le_of_nnreal_lem_13 {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) ≤ 3 * ω := by
  have aux_sym_1386 : (1 : ℝ) ≤ p := by norm_cast; omega
  have key := le_of_card_lem_6 (aux_sym_1150 p) ω (card_eq_lem_58 hp) fun i ⟨hi1, aux_sym_3241⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ aux_sym_1386 (by omega)
      rw [zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ * (p * ω) = ω := by field_simp
      nlinarith [inv_pos.mpr (zero_lt_one.trans_le aux_sym_1386)]
    · exact h (by simpa using And.intro hi1 aux_sym_3241)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ aux_sym_1386 (by omega)
      rw [zpow_one] at hle
      linarith
  exact_mod_cast key

end Three

end aux_sym_4249.aux_sym_1256.AuxNs5099
