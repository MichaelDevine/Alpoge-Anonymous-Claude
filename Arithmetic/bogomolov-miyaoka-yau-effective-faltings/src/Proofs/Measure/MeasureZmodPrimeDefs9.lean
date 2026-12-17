module

public import Proofs.Measure.MeasurableMeasureIntegral5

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
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem nnreal_eq_lem_20 (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem indicator_eq_of_nnreal_lem (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace AuxNs3685
variable (h : AuxNs3685 k f)
include h
theorem continuous_lem_6 : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.aux_sym_10973 ω ω').continuous
theorem aux_eq_zero_lem_5 (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem aux_le_lem_10461 (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [aux_eq_lem_5208 hμ.le, aux_eq_lem_5208 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.aux_sym_10973 _ _) hμ.le).trans_eq ?_
  rw [nnreal_eq_lem_20 hμ.le, nnreal_eq_lem_20 hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem aux_lem_16368 (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.continuous_lem_6.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have aux_sym_10973 := h.aux_le_lem_10461 (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.aux_eq_zero_lem_5 (γ := 0) rfl] at aux_sym_10973
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at aux_sym_10973
  exact (NNReal.coe_le_coe.1 aux_sym_10973).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem aux_eq_lem_13212 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem indicator_eq_lem_5 (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end AuxNs3685

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def aux_sym_363 (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - aux_sym_10664 N ω) / 2
open Classical in
def aux_sym_10411 (ω : ℝ≥0) : ℝ≥0 := if aux_decl_26 N ω s = t then aux_sym_10664 N ω else 0

theorem card_le_of_nnreal_lem_9 (ω : ℝ≥0) : aux_sym_10664 N ω ≤ N.card * ω := by simpa using sum_le_lem_209 N fun _ => ω
theorem aux_eq_zero_lem_1140 : aux_sym_10664 N 0 = 0 := by simpa using card_le_of_nnreal_lem_9 N 0
theorem card_le_of_nnreal_lem_13 (ω ω' : ℝ≥0) : |(aux_sym_10664 N ω : ℝ) - aux_sym_10664 N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using sum_le_lem_360 N (fun _ => ω) fun _ => ω'
theorem card_eq_of_nnreal_lem_3 (ω : ℝ≥0) : (aux_sym_363 N ω : ℝ) = (N.card * ω - aux_sym_10664 N ω) / 2 := by
  simp [aux_sym_363, NNReal.coe_sub (card_le_of_nnreal_lem_9 N ω)]
theorem card_lem_38 : AuxNs3685 N.card (aux_sym_363 N) where
  zero := by simp [aux_sym_363]
  aux_sym_10973 ω ω' := by
    have h₁ := abs_le.1 (card_le_of_nnreal_lem_13 N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [card_eq_of_nnreal_lem_3, card_eq_of_nnreal_lem_3, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem card_le_of_nnreal_lem_12 {ω ω' : ℝ≥0} (h : aux_decl_26 N ω s ≠ aux_decl_26 N ω' s) : (aux_sym_10664 N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have aux_sym_10973 := (abs_le.1 (card_le_of_nnreal_lem_13 N ω ω')).2
  rcases aux_sym_5000 N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [aux_sym_10664, e]; positivity
    · rwa [show aux_sym_10664 N ω' = 0 from e, NNReal.coe_zero, sub_zero] at aux_sym_10973
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem card_lem_41 : AuxNs3685 N.card (aux_sym_10411 N s t) where
  zero := by simp [aux_sym_10411, aux_eq_zero_lem_1140]
  aux_sym_10973 ω ω' := by
    unfold aux_sym_10411
    split_ifs with h h' h'
    · exact card_le_of_nnreal_lem_13 N ω ω'
    · simpa using card_le_of_nnreal_lem_12 N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using card_le_of_nnreal_lem_12 N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem aux_ne_zero_lem_296 (h : hom (aux_sym_10411 N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ aux_decl_26 N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((card_lem_41 N s t).aux_eq_zero_lem_5 e), by_contra fun e => h (by simp [hom, aux_sym_10411, e])⟩
theorem eq_zero_of_nnreal_lem_26 {ω : ℝ≥0} (h : 0 < aux_sym_10664 N ω → aux_decl_26 N ω s = t) :
    aux_sym_10411 N s t ω = aux_sym_10664 N ω ∧ ∀ u, u ≠ t → aux_sym_10411 N s u ω = 0 := by
  rcases eq_zero_or_pos (aux_sym_10664 N ω) with e | e
  · simp [aux_sym_10411, e]
  · exact ⟨by simp [aux_sym_10411, h e], fun u hu => by simp [aux_sym_10411, h e, hu.symm]⟩

theorem card_indicator_ne_zero_lem (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (aux_sym_363 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (aux_sym_10411 N s u) γ μ = 0) ∧
      hom (aux_sym_363 N) γ μ + hom (aux_sym_10411 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(card_lem_38 N).aux_eq_zero_lem_5 h, (card_lem_41 N s _).aux_eq_zero_lem_5 h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := card_lt_lem_24 N (γ μ / μ.toNNReal) (by rw [nnreal_eq_lem_20 pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, nnreal_eq_lem_20 pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := eq_zero_of_nnreal_lem_26 N s s fun e => congrFun (r.2 e) s
  have b : hom (aux_sym_363 N) γ μ = μ.toNNReal := by
    have : aux_sym_363 N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [card_eq_of_nnreal_lem_3, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, aux_eq_lem_5208 pos.le, g.1, r.1, nnreal_eq_lem_20 pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem zmod_ne_lem_4 {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem card_eq_lem_58 : (aux_sym_1150 p).card = 3 := by
  rw [aux_sym_1150, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast zmod_ne_lem_4 hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast zmod_ne_lem_4 hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast zmod_ne_lem_4 hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem zmod_ne_lem_5 : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  zmod_ne_lem_4 hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem zmod_eq_zero_of_nnreal_lem_2 (ω : ℝ≥0) :
    aux_sym_10411 (aux_sym_1150 p) (6 : ZMod p) (6 : ZMod p) ω + aux_sym_10411 (aux_sym_1150 p) (6 : ZMod p) (2 : ZMod p) ω = aux_sym_10664 (aux_sym_1150 p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → aux_sym_10411 (aux_sym_1150 p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (aux_sym_10664 (aux_sym_1150 p) ω) with e | e
  · simp [aux_sym_10411, e]
  rcases aux_sym_3507 ω hp e with h | h
  · have g := eq_zero_of_nnreal_lem_26 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zmod_ne_lem_5 hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := eq_zero_of_nnreal_lem_26 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zmod_ne_lem_5 hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem aux_sym_6851 {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ aux_decl_26 (aux_sym_1150 p) ω s = s := by
  have card := card_eq_lem_58 hp
  rcases le_total ω 1 with h | h
  · have r := card_lt_lem_24 (aux_sym_1150 p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := lt_of_card_lem_3 (aux_sym_1150 p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem le_of_nnreal_lem_13 {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast le_of_card_lem_6 (aux_sym_1150 p) ω (card_eq_lem_58 hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have : (p : ℝ) ^ (i + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have : (p : ℝ) ^ (1 : ℤ) ≤ p ^ i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three

end aux_sym_4249.aux_sym_1256.AuxNs5099
