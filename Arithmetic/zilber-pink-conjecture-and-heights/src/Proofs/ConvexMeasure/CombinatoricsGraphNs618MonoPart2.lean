module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure534

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree

theorem ConvexMeasureNs1712.mono {κ κ' : ℕ} {ω : ConvexMeasureNs10} {m : ℕ} {ℓ S wd : ℝ} {n q : ℕ}
    (hB : ConvexMeasureNs1712 κ' ω m ℓ S wd n q) (hκ : κ ≤ κ') (h1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S) :
    ConvexMeasureNs1712 κ ω m ℓ S wd n q := by
  refine ⟨fun P hP => le_trans ?_ (hB.1 P hP), hB.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hκ) (by positivity)

namespace ConvexMeasureNs680
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem convex_measure_le_lem_4318 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : (10 : ℝ) ^ 6 ≤ m := hR.m_ge

theorem exp_le_lem_142 (g : CoreArithmeticNs2422) (L : ℕ) : 0 < g.convexMeasureDef_266 L :=
  mul_pos g.val_fld_5168 (Real.exp_pos _)

theorem convex_measure_le_lem_1884 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : 1 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  exact le_trans (one_le_pow₀ hm) hR.prop_fld_1016

theorem convex_measure_le_lem_794 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : (1 : ℝ) ≤ k :=
  le_trans (one_le_pow₀ hR.convex_measure_le_lem_1884) hR.artin_galois_le_lem_1336

theorem convex_measure_le_lem_1970 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : 8 * g.convexMeasureDef_266 L ≤ wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj := exp_le_lem_142 g L
  have h_dvd_hyp_98 : (8 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) :=
    le_trans hm (le_self_pow₀ (by linarith) (by omega))
  nlinarith [hR.prop_fld_1486]

theorem convex_measure_lt_lem_346 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : 0 < wd := by
  have := hR.convex_measure_le_lem_1970; have := exp_le_lem_142 g L; linarith

theorem convex_measure_le_lem_3180 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : 8 * g.convexMeasureDef_266 L ≤ (m : ℝ) * wd := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.convex_measure_le_lem_1970; have := hR.convex_measure_lt_lem_346
  nlinarith

theorem convex_measure_le_lem_472 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) :
    8 * ((m : ℝ) * wd) ≤ (m : ℝ) ^ 2 * wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.convex_measure_lt_lem_346
  have : (m : ℝ) ^ 2 * wd = m * (m * wd) := by ring
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) (by assumption)
  rw [this]; nlinarith

end ConvexMeasureNs680

theorem exp_le_lem_476 (g : CoreArithmeticNs2422) : Real.exp g.η ≤ 50 / 49 := by
  have h := Real.exp_bound_div_one_sub_of_interval' g.val_fld_6058 (by linarith [g.prop_fld_1322])
  have : 1 / (1 - g.η) ≤ 50 / 49 := by
    rw [div_le_div_iff₀ (by linarith [g.prop_fld_1322]) (by norm_num)]; linarith [g.prop_fld_1322]
  linarith

theorem convex_measure_prop_of_sum_lem_24 {A : ℕ} (f : Fin A × Fin A → ℝ) :
    ∑ x : Fin (A * A), f (finProdFinEquiv.symm x) = ∑ α : Fin A, ∑ a : Fin A, f (α, a) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

namespace ConvexMeasureNs680
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem exp_mem_lem (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) {t : ℕ}
    (h1 : 0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (t * g.η))
    (h2 : g.β * Real.exp (t * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    g.β * Real.exp (t * g.η) / ((m : ℝ) ^ 2 * wd) ∈ Set.Icc (3 / 4 : ℝ) 2 := by
  have ha : 0 < (m : ℝ) ^ 2 * wd := by
    have := hR.convex_measure_lt_lem_346
    have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
    positivity
  have he := exp_le_lem_476 g
  constructor
  · rw [le_div_iff₀ ha]; linarith
  · rw [div_le_iff₀ ha]; nlinarith

theorem exp_eq_lem_44 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) {iA artinGaloisDef_970 : ℕ → ℕ}
    (hE : ∀ α < 2 ^ h, iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K ∧
      0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
      0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) ∧
      g.β * Real.exp (artinGaloisDef_970 α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    ExpStruct32 g L m (2 ^ h) k wd (fun α => g.β * Real.exp (artinGaloisDef_970 α * g.η) / ((m : ℝ) ^ 2 * wd)) iA artinGaloisDef_970 where
  m_ge := by have := hR.m_ge; exact_mod_cast (show (12 : ℝ) ≤ m by linarith)
  combinatorics_graph_lt_lem_578 := Nat.one_le_two_pow
  prop_fld_2158 := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have : (m : ℝ) ≤ 2 ^ h := le_trans (le_self_pow₀ hm (by norm_num)) hR.ideal_prime_card_le_lem_2
    exact_mod_cast this
  core_arithmetic_lt_lem_774 := hR.core_arithmetic_lt_lem_774
  prop_fld_1126 := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hp : (m : ℝ) ≤ (m : ℝ) ^ 40 := le_self_pow₀ hm (by norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
    calc (m : ℝ) * g.η ≤ (m : ℝ) * ((m : ℝ) ^ 40)⁻¹ :=
          mul_le_mul_of_nonneg_left hR.prop_fld_1322 (by linarith)
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; exact hp
  k_pos := by have := hR.convex_measure_le_lem_794; exact_mod_cast this
  sqrt_lt_lem_10 := hR.convex_measure_lt_lem_346
  submodule_exists_lem_2 := fun α hα => hR.exp_mem_lem (hE α hα).2.2.2.2.1 (hE α hα).2.2.2.2.2
  tiles := by
    intro α hα
    obtain ⟨h0, h1, h2, -, -, -⟩ := hE α hα
    refine ⟨?_, h0, h1⟩
    have hM := hR.convex_measure_le_lem_3180
    have hj := exp_le_lem_142 g L
    have hlt : g.β * Real.exp (L * g.η) < g.β * Real.exp (iA α * g.η) := by
      have : g.convexMeasureDef_266 L = g.β * Real.exp (L * g.η) := rfl
      linarith
    have h3 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hlt g.val_fld_5168.le)
    have h4 := lt_of_mul_lt_mul_right h3 g.val_fld_6058.le
    exact_mod_cast h4.le
  prop_fld_268 := by
    intro α hα
    obtain ⟨-, -, -, -, h1, h2⟩ := hE α hα
    obtain ⟨hr1, norm_le_lem_480⟩ := hR.exp_mem_lem h1 h2
    have h_deriv_hyp_20 := hR.convex_measure_lt_lem_346
    have hk := hR.convex_measure_le_lem_794
    have hj := exp_le_lem_142 g L
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hkj := hR.prop_fld_1614
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  top_eq := by
    intro α hα
    have ha : (m : ℝ) ^ 2 * wd ≠ 0 := by
      have := hR.convex_measure_lt_lem_346
      have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
      positivity
    exact div_mul_cancel₀ _ ha
  abs_le_lem_1646 := by
    intro α hα
    obtain ⟨-, -, h2, -, -, -⟩ := hE α hα
    have hM := hR.convex_measure_le_lem_3180
    have hj := exp_le_lem_142 g L
    linarith


theorem convex_measure_le_lem_788 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : g.β ≤ g.convexMeasureDef_266 L / 3 := by
  have hk := hR.convex_measure_le_lem_794
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have artin_galois_eq_lem_8704 : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hm)
  have h_step_hyp_868 : 3 ≤ g.expDef_32 L := by have := hR.prop_fld_1096; nlinarith
  show g.β ≤ g.β * g.expDef_32 L / 3
  have := g.val_fld_5168
  rw [le_div_iff₀ (by norm_num)]; nlinarith

theorem convex_measure_le_lem_1112 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
  have hS := hR.convex_measure_le_lem_1884
  have hk := hR.convex_measure_le_lem_794
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have matrix_linear_eq_zero_lem_508 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have artin_galois_eq_lem_8704 : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk matrix_linear_eq_zero_lem_508
  have h_step_hyp_868 : 1 ≤ g.expDef_32 L := by have := hR.prop_fld_1096; nlinarith
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS h_step_hyp_868)) hR.prop_fld_2196
  have hj : 1 ≤ g.convexMeasureDef_266 L := one_le_mul_of_one_le_of_one_le hβ h_step_hyp_868
  have h_deriv_hyp_20 := hR.convex_measure_le_lem_1970
  have h1 : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le matrix_linear_eq_zero_lem_508 (by linarith)
  nlinarith

theorem log_le_lem_662 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) {c : ℕ} (hc : 2 ≤ c) :
    2000 * Real.log m ≤ ℓ ^ c := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hS : ((40 * κ : ℕ) : ℝ) * Real.log m ≤ ℓ := by
    have := Real.log_le_log (pow_pos (by linarith) _) hR.prop_fld_1016
    rw [Real.log_pow] at this; linarith [hR.log_le_fld_66]
  have hκ : (400 : ℝ) ≤ ((40 * κ : ℕ) : ℝ) := by
    have := hR.prop_fld_1102; exact_mod_cast (by omega : 400 ≤ 40 * κ)
  have hℓ := hR.prop_fld_920
  have h2 : ℓ ^ 2 ≤ ℓ ^ c := pow_le_pow_right₀ (by linarith) hc
  nlinarith [mul_le_mul_of_nonneg_right hκ hlm]

theorem convex_measure_le_lem_2352 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : ((2 ^ h * 2 ^ h : ℕ) : ℝ) ≤ S ^ 3 := by
  have hm : (4 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hA := hR.core_arithmetic_le_lem_2526
  have hS := hR.convex_measure_le_lem_1884
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h12 : (2 : ℝ) ^ h * 2 ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    calc (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul hA hA h_ne_zero_hyp_1368 (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h13 : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ) := by
    calc 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) * (m : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ) ^ 13 := by ring
      _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ (by linarith) (by have := hR.prop_fld_1102; omega)
  push_cast
  calc (2 : ℝ) ^ h * 2 ^ h ≤ S := h12.trans (h13.trans hR.prop_fld_1016)
    _ ≤ S ^ 3 := le_self_pow₀ hS (by norm_num)

end ConvexMeasureNs680

theorem convex_measure_le_lem_162 {ℓ : ℝ} {κ' κ c : ℕ} (hℓ : 200 ≤ ℓ) (hκ' : κ' ≤ κ) (h_step_hyp_48100 : 10 ≤ κ) (hc : 3 * κ ≤ c) :
    4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ ^ c := by
  have h1 : (1 : ℝ) ≤ ℓ := by linarith
  have h2 : 200 * ℓ ≤ ℓ ^ 2 := by nlinarith
  calc 4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ * (ℓ ^ 2) ^ (κ' + 3) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _)
          (by linarith)
    _ = ℓ ^ (2 * κ' + 7) := by ring
    _ ≤ ℓ ^ c := pow_le_pow_right₀ h1 (by omega)

end AnalyticZeroFree
