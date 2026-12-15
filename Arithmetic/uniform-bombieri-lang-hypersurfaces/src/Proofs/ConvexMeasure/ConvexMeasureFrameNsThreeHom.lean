module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)
structure ConvexMeasureThreeNs (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  IsSumZmodLePred8 : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}
theorem convex_measure_le_lem_1304 (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem convex_measure_eq_zero_lem_240 (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem convex_measure_eq_lem_1504 (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace ConvexMeasureThreeNs
variable (h : ConvexMeasureThreeNs k f)
include h
theorem cont_eq_lem_16 : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.IsSumZmodLePred8 ω ω').continuous
theorem abs_eq_zero_lem (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem prime_abs_le_lem_10 (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [convex_measure_le_lem_1304 hμ.le, convex_measure_le_lem_1304 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.IsSumZmodLePred8 _ _) hμ.le).trans_eq ?_
  rw [convex_measure_eq_zero_lem_240 hμ.le, convex_measure_eq_zero_lem_240 hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem convex_measure_eq_lem_3674 (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.cont_eq_lem_16.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have IsSumZmodLePred8 := h.prime_abs_le_lem_10 (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.abs_eq_zero_lem (γ := 0) rfl] at IsSumZmodLePred8
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at IsSumZmodLePred8
  exact (NNReal.coe_le_coe.1 IsSumZmodLePred8).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem abs_lt_lem_426 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem zmod_lt_lem_18 (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end ConvexMeasureThreeNs

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def ArtinGaloisStruct12 (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - zmodZmodDef_264 N ω) / 2
open Classical in
def abelian_heights_eq_lem_3072 (ω : ℝ≥0) : ℝ≥0 := if val_exists_lem N ω s = t then zmodZmodDef_264 N ω else 0

theorem card_eq_zero_lem_22 (ω : ℝ≥0) : zmodZmodDef_264 N ω ≤ N.card * ω := by simpa using sum_le_lem_710 N fun _ => ω
theorem card_abs_eq_zero_lem_6 : zmodZmodDef_264 N 0 = 0 := by simpa using card_eq_zero_lem_22 N 0
theorem card_abs_le_lem_70 (ω ω' : ℝ≥0) : |(zmodZmodDef_264 N ω : ℝ) - zmodZmodDef_264 N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using abs_sum_eq_zero_lem_14 N (fun _ => ω) fun _ => ω'
theorem card_eq_lem_176 (ω : ℝ≥0) : (ArtinGaloisStruct12 N ω : ℝ) = (N.card * ω - zmodZmodDef_264 N ω) / 2 := by
  simp [ArtinGaloisStruct12, NNReal.coe_sub (card_eq_zero_lem_22 N ω)]
theorem card_prop_lem_12 : ConvexMeasureThreeNs N.card (ArtinGaloisStruct12 N) where
  zero := by simp [ArtinGaloisStruct12]
  IsSumZmodLePred8 ω ω' := by
    have h₁ := abs_le.1 (card_abs_le_lem_70 N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [card_eq_lem_176, card_eq_lem_176, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem card_abs_le_lem_66 {ω ω' : ℝ≥0} (h : val_exists_lem N ω s ≠ val_exists_lem N ω' s) : (zmodZmodDef_264 N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have IsSumZmodLePred8 := (abs_le.1 (card_abs_le_lem_70 N ω ω')).2
  rcases abs_sum_eq_zero_lem_4 N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [zmodZmodDef_264, e]; positivity
    · rwa [show zmodZmodDef_264 N ω' = 0 from e, NNReal.coe_zero, sub_zero] at IsSumZmodLePred8
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem card_prop_lem_16 : ConvexMeasureThreeNs N.card (abelian_heights_eq_lem_3072 N s t) where
  zero := by simp [abelian_heights_eq_lem_3072, card_abs_eq_zero_lem_6]
  IsSumZmodLePred8 ω ω' := by
    unfold abelian_heights_eq_lem_3072
    split_ifs with h h' h'
    · exact card_abs_le_lem_70 N ω ω'
    · simpa using card_abs_le_lem_66 N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using card_abs_le_lem_66 N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem convex_measure_ne_zero_lem_44 (h : hom (abelian_heights_eq_lem_3072 N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ val_exists_lem N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((card_prop_lem_16 N s t).abs_eq_zero_lem e), by_contra fun e => h (by simp [hom, abelian_heights_eq_lem_3072, e])⟩
theorem convex_measure_eq_zero_lem_616 {ω : ℝ≥0} (h : 0 < zmodZmodDef_264 N ω → val_exists_lem N ω s = t) :
    abelian_heights_eq_lem_3072 N s t ω = zmodZmodDef_264 N ω ∧ ∀ u, u ≠ t → abelian_heights_eq_lem_3072 N s u ω = 0 := by
  rcases eq_zero_or_pos (zmodZmodDef_264 N ω) with e | e
  · simp [abelian_heights_eq_lem_3072, e]
  · exact ⟨by simp [abelian_heights_eq_lem_3072, h e], fun u hu => by simp [abelian_heights_eq_lem_3072, h e, hu.symm]⟩

theorem card_abs_ne_zero_lem_4 (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (ArtinGaloisStruct12 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (abelian_heights_eq_lem_3072 N s u) γ μ = 0) ∧
      hom (ArtinGaloisStruct12 N) γ μ + hom (abelian_heights_eq_lem_3072 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(card_prop_lem_12 N).abs_eq_zero_lem h, (card_prop_lem_16 N s _).abs_eq_zero_lem h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := card_lt_lem_54 N (γ μ / μ.toNNReal) (by rw [convex_measure_eq_zero_lem_240 pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, convex_measure_eq_zero_lem_240 pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := convex_measure_eq_zero_lem_616 N s s fun e => congrFun (r.2 e) s
  have b : hom (ArtinGaloisStruct12 N) γ μ = μ.toNNReal := by
    have : ArtinGaloisStruct12 N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [card_eq_lem_176, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, convex_measure_le_lem_1304 pos.le, g.1, r.1, convex_measure_eq_zero_lem_240 pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem card_zmod_ne_lem_10 {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem card_zmod_ne_lem_8 : (zmodDef_28 p).card = 3 := by
  rw [zmodDef_28, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast card_zmod_ne_lem_10 hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast card_zmod_ne_lem_10 hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast card_zmod_ne_lem_10 hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem zmod_ne_lem_30 : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  card_zmod_ne_lem_10 hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem zmod_eq_zero_lem_74 (ω : ℝ≥0) :
    abelian_heights_eq_lem_3072 (zmodDef_28 p) (6 : ZMod p) (6 : ZMod p) ω + abelian_heights_eq_lem_3072 (zmodDef_28 p) (6 : ZMod p) (2 : ZMod p) ω = zmodZmodDef_264 (zmodDef_28 p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → abelian_heights_eq_lem_3072 (zmodDef_28 p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (zmodZmodDef_264 (zmodDef_28 p) ω) with e | e
  · simp [abelian_heights_eq_lem_3072, e]
  rcases zmod_eq_lem_354 ω hp e with h | h
  · have g := convex_measure_eq_zero_lem_616 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zmod_ne_lem_30 hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := convex_measure_eq_zero_lem_616 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zmod_ne_lem_30 hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem contNormDef {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ val_exists_lem (zmodDef_28 p) ω s = s := by
  have card := card_zmod_ne_lem_8 hp
  rcases le_total ω 1 with h | h
  · have r := card_lt_lem_54 (zmodDef_28 p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := convex_measure_lt_of_card_lem (zmodDef_28 p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem convex_measure_le_lem_292 {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast convex_measure_le_of_card_lem_2 (zmodDef_28 p) ω (card_zmod_ne_lem_8 hp) fun i hi' => ?_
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

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
