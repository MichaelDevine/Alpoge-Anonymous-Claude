module

public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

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
  simp [hom, Real.coe_toNNReal _ hμ]

theorem convex_measure_eq_zero_lem_240 (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal _ hμ]

theorem convex_measure_eq_lem_1504 (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_div_cancel_right₀, mul_comm]

namespace ConvexMeasureThreeNs

variable (h : ConvexMeasureThreeNs k f)

include h

theorem cont_eq_lem_16 : Continuous f := (LipschitzWith.of_dist_le_mul fun ω ω' => by
    simpa only [NNReal.dist_eq] using h.IsSumZmodLePred8 ω ω').continuous

theorem abs_eq_zero_lem (h0 : γ μ = 0) : hom f γ μ = 0 := by
  simp [hom, h0, h.zero]

theorem prime_abs_le_lem_10 (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [convex_measure_le_lem_1304 hμ.le, convex_measure_le_lem_1304 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have := h.IsSumZmodLePred8 (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  rw [convex_measure_eq_zero_lem_240 hμ.le, convex_measure_eq_zero_lem_240 hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at this
  exact (mul_le_mul_of_nonneg_left this hμ.le).trans_eq (by field_simp)

private theorem submodule_le_lem_270 (γ : ℝ → ℝ≥0) (μ : ℝ) : hom f γ μ ≤ k * γ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hom, Real.toNNReal_of_nonpos hμ]
  simpa [h.abs_eq_zero_lem (γ := 0) rfl, ← NNReal.coe_le_coe] using h.prime_abs_le_lem_10 (γ' := 0) hμ

omit [Fact p.Prime] in
theorem convex_measure_eq_lem_3674 (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    (h.cont_eq_lem_16.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (submodule_le_lem_270 h γ μ).trans (by gcongr; exact hC ⟨μ, hμ, rfl⟩)

theorem abs_lt_lem_426 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem zmod_lt_lem_18 (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]

end ConvexMeasureThreeNs

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def ArtinGaloisStruct12 (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - zmodZmodDef_264 N ω) / 2

open Classical in
def abelian_heights_eq_lem_3072 (ω : ℝ≥0) : ℝ≥0 := if val_exists_lem N ω s = t then zmodZmodDef_264 N ω else 0

theorem card_eq_zero_lem_22 (ω : ℝ≥0) : zmodZmodDef_264 N ω ≤ N.card * ω := by
  simpa using sum_le_lem_710 N (fun _ => ω)

theorem card_abs_eq_zero_lem_6 : zmodZmodDef_264 N 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using card_eq_zero_lem_22 N 0)

theorem card_abs_le_lem_70 (ω ω' : ℝ≥0) : |(zmodZmodDef_264 N ω : ℝ) - zmodZmodDef_264 N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using abs_sum_eq_zero_lem_14 N (fun _ => ω) (fun _ => ω')

theorem card_eq_lem_176 (ω : ℝ≥0) : (ArtinGaloisStruct12 N ω : ℝ) = (N.card * ω - zmodZmodDef_264 N ω) / 2 := by
  rw [ArtinGaloisStruct12, NNReal.coe_div, NNReal.coe_sub (card_eq_zero_lem_22 N ω)]; push_cast; ring

theorem card_prop_lem_12 : ConvexMeasureThreeNs N.card (ArtinGaloisStruct12 N) := by
  refine ⟨by rw [← NNReal.coe_eq_zero, card_eq_lem_176, card_abs_eq_zero_lem_6]; simp, fun ω ω' => ?_⟩
  rw [card_eq_lem_176, card_eq_lem_176, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (card_abs_le_lem_70 N ω ω')
  have hc : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) hc,
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) hc]

theorem card_abs_le_lem_66 {ω ω' : ℝ≥0} (h : val_exists_lem N ω s ≠ val_exists_lem N ω' s) :
    (zmodZmodDef_264 N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hl := abs_le.mp (card_abs_le_lem_70 N ω ω')
  rcases abs_sum_eq_zero_lem_4 N _ _ (fun e => h (congrFun e s)) with h0 | h0
  · rcases min_eq_iff.mp h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [show zmodZmodDef_264 N ω = 0 from h0, NNReal.coe_zero]; positivity
    · rw [show zmodZmodDef_264 N ω' = 0 from h0, NNReal.coe_zero] at hl; linarith [hl.2]
  · simp only [Finset.sum_const, nsmul_eq_mul] at h0
    change (zmodZmodDef_264 N ω : ℝ) + zmodZmodDef_264 N ω' ≤ _ at h0
    linarith [(zmodZmodDef_264 N ω').coe_nonneg]

theorem card_prop_lem_16 : ConvexMeasureThreeNs N.card (abelian_heights_eq_lem_3072 N s t) := by
  refine ⟨by simp [abelian_heights_eq_lem_3072, card_abs_eq_zero_lem_6], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold abelian_heights_eq_lem_3072
  split_ifs with h h' h'
  · exact card_abs_le_lem_70 N ω ω'
  · simpa using card_abs_le_lem_66 N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using card_abs_le_lem_66 N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp; positivity

theorem convex_measure_ne_zero_lem_44 (h : hom (abelian_heights_eq_lem_3072 N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ val_exists_lem N (γ μ / μ.toNNReal) s = t := by
  unfold hom abelian_heights_eq_lem_3072 at h
  exact ⟨fun h0 => h (by simp [h0, card_abs_eq_zero_lem_6]), by_contra fun ht => h (by simp [ht])⟩

theorem convex_measure_eq_zero_lem_616 {ω : ℝ≥0} (h : 0 < zmodZmodDef_264 N ω → val_exists_lem N ω s = t) :
    abelian_heights_eq_lem_3072 N s t ω = zmodZmodDef_264 N ω ∧ ∀ u, u ≠ t → abelian_heights_eq_lem_3072 N s u ω = 0 := by
  rcases eq_zero_or_pos (zmodZmodDef_264 N ω) with h0 | hpos
  · simp [abelian_heights_eq_lem_3072, h0]
  · exact ⟨by simp [abelian_heights_eq_lem_3072, h hpos], fun u hu => by simp [abelian_heights_eq_lem_3072, h hpos, hu.symm]⟩

theorem card_abs_ne_zero_lem_4 (hμ : 1 ≤ μ)
    (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (ArtinGaloisStruct12 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (abelian_heights_eq_lem_3072 N s u) γ μ = 0) ∧
      hom (ArtinGaloisStruct12 N) γ μ + hom (abelian_heights_eq_lem_3072 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  rcases h with h0 | ⟨h1, h2⟩
  · simp [h0, hom, ArtinGaloisStruct12, abelian_heights_eq_lem_3072, card_abs_eq_zero_lem_6]
  set ω := γ μ / μ.toNNReal with hω
  have h_le_hyp_8598 : (ω : ℝ) = γ μ / μ := convex_measure_eq_zero_lem_240 hμ0 _
  have hμp : (0 : ℝ) < μ := by linarith
  obtain ⟨hd, hφ⟩ := card_lt_lem_54 N ω
    (by rw [h_le_hyp_8598, mul_div_assoc', le_div_iff₀ hμp]; linarith)
    (by rw [← NNReal.coe_le_coe, h_le_hyp_8598, NNReal.coe_one, div_le_one hμp]; exact h2)
  obtain ⟨hgs, hgu⟩ := convex_measure_eq_zero_lem_616 N s s (ω := ω) fun hp => congrFun (hφ hp) s
  have hγ : γ μ ≠ 0 := fun h0 => by rw [h0, NNReal.coe_zero, mul_zero] at h1; linarith
  have hB : (hom (ArtinGaloisStruct12 N) γ μ : ℝ) = μ := by rw [convex_measure_le_lem_1304 hμ0, ← hω, card_eq_lem_176, hd]; ring
  refine ⟨NNReal.coe_injective (by simp [hγ, hB, Real.coe_toNNReal _ hμ0]),
    fun u hu => by simp [hom, ← hω, hgu u hu], ?_⟩
  have hle : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hμ0]; push_cast; linarith
  apply NNReal.coe_injective
  rw [NNReal.coe_add, hB, convex_measure_le_lem_1304 hμ0, ← hω, hgs, hd, NNReal.coe_sub hle,
    Real.coe_toNNReal _ hμ0, h_le_hyp_8598]
  push_cast
  field_simp
  ring

section Three

variable (hp : 7 ≤ p)

include hp

theorem card_zmod_ne_lem_10 {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem card_zmod_ne_lem_8 : (zmodDef_28 p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) :
      (a : ZMod p) ≠ b := card_zmod_ne_lem_10 hp hab ha hb
  rw [zmodDef_28, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by simpa using h 2 3, rfl⟩

theorem zmod_ne_lem_30 : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun h =>
  card_zmod_ne_lem_10 hp (a := 6) (b := 2) (by decide) (by decide) (by decide)
    (by exact_mod_cast OnePoint.coe_injective h)

theorem zmod_eq_zero_lem_74 (ω : ℝ≥0) :
    abelian_heights_eq_lem_3072 (zmodDef_28 p) (6 : ZMod p) (6 : ZMod p) ω + abelian_heights_eq_lem_3072 (zmodDef_28 p) (6 : ZMod p) (2 : ZMod p) ω =
            zmodZmodDef_264 (zmodDef_28 p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        abelian_heights_eq_lem_3072 (zmodDef_28 p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (zmodZmodDef_264 (zmodDef_28 p) ω) with h0 | hpos
  · simp [abelian_heights_eq_lem_3072, h0]
  rcases zmod_eq_lem_354 ω hp hpos with core_arithmetic_eq_lem_23628 | h2
  · obtain ⟨ht, hu⟩ := convex_measure_eq_zero_lem_616 _ _ _ fun _ => core_arithmetic_eq_lem_23628
    exact ⟨by rw [ht, hu _ (Ne.symm (zmod_ne_lem_30 hp)), add_zero], fun u h_ne_zero_hyp_1914 _ => hu u h_ne_zero_hyp_1914⟩
  · obtain ⟨ht, hu⟩ := convex_measure_eq_zero_lem_616 _ _ _ fun _ => h2
    exact ⟨by rw [ht, hu _ (zmod_ne_lem_30 hp), zero_add], fun u _ hu2 => hu u hu2⟩

theorem contNormDef {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ val_exists_lem (zmodDef_28 p) ω s = s := by
  have hc := card_zmod_ne_lem_8 hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := card_lt_lem_54 (zmodDef_28 p) ω (by rw [hc]; push_cast; linarith) hω
    norm_num [hc] at hd
    have h_step_hyp_25444 : (ω : ℝ) ≤ 1 := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := convex_measure_lt_of_card_lem (zmodDef_28 p) ω hc hω
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    have h_step_hyp_25444 : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩

theorem convex_measure_le_lem_292 {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) ≤ 3 * ω := by
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ p := by norm_cast; omega
  have key := convex_measure_le_of_card_lem_2 (zmodDef_28 p) ω (card_zmod_ne_lem_8 hp) fun i ⟨hi1, norm_le_lem_352⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ polynomial_rings_eq_lem_774 (by omega)
      rw [zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ * (p * ω) = ω := by field_simp
      nlinarith [inv_pos.mpr (zero_lt_one.trans_le polynomial_rings_eq_lem_774)]
    · exact h (by simpa using And.intro hi1 norm_le_lem_352)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ polynomial_rings_eq_lem_774 (by omega)
      rw [zpow_one] at hle
      linarith
  exact_mod_cast key

end Three

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
