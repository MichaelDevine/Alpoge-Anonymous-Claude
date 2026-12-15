module
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticLt
public import Proofs.CoreArithmetic.ConvexMeasureNs80CoreArithmetic1222

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

theorem card_iff_lem_8 {C : ℕ → Prop} [DecidablePred C] (hC : ∀ {m n : ℕ}, m ≤ n → C n → C m) {r : ℕ}
    (hr : ∀ n, C n → n < r) (ν : ℕ) : C ν ↔ ν < ((Finset.range r).filter C).card := by
  constructor
  · intro hν
    have hs : Finset.range (ν + 1) ⊆ (Finset.range r).filter C := by
      intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (by omega) (hr ν hν), hC (by omega) hν⟩
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega
  · intro hlt
    by_contra hν
    have hs : (Finset.range r).filter C ⊆ Finset.range ν := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra h_le_hyp_2714
      exact hν (hC (by omega) hm.2)
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega

theorem combinatorics_graph_iff_lem_278 {η β : ℝ} (hβ : β ≤ 4) {r h₀ : ℕ} (x : Fin (convexMeasureDef_68 β r + 1) × Fin (2 ^ h₀))
    (k : ℤ) (ν : ℕ) :
    (((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * CoreArithmeticNs3006 1 η β r (x.1 : ℕ) ν k) ↔ ν < IsCardLePred124 η β r h₀ x k := by
  unfold IsCardLePred124
  classical
  convert card_iff_lem_8 (C := fun ν => ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * CoreArithmeticNs3006 1 η β r (x.1 : ℕ) ν k)
    ?_ ?_ ν
  · intro m n hmn hn
    exact hn.trans (mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_9576 one_pos η β r (Nat.lt_succ_iff.mp x.1.isLt) k hmn) (by positivity))
  · intro n hn
    by_contra hnr
    rw [core_arithmetic_eq_zero_lem_484 one_pos η hβ r _ (not_lt.mp hnr), mul_zero] at hn
    exact absurd hn (not_le.mpr (by positivity))

theorem combinatorics_graph_prop_lem_514 {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : β ≤ 4) (φ : Φ)
    (i : Fin (r + 1)) (x : CoreArithmeticStruct448 β r h₀) :
    IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      convexMeasureDef_310 r (coreArithmeticDef_1922 η β r h₀) (coreArithmeticDef_1580 φ i x) := by
  funext j k
  simp only [IsCoreArithmeticLePred38, convexMeasureDef_854, convexMeasureDef_310, AbelianHeightsNs136.IsCoreArithmeticLtPred22, convexMeasureDef_848, coreArithmeticDef_1922, coreArithmeticDef_1580, core_arithmetic_eq_lem_7662 hh]
  have hi := i.isLt
  have key := combinatorics_graph_iff_lem_278 (η := η) hβ x.1 k ((i : ℕ) + j)
  by_cases hc : ((x.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * CoreArithmeticNs3006 1 η β r (x.1.1 : ℕ) ((i : ℕ) + j) k
  · have hj : j < IsCardLePred124 η β r h₀ x.1 k + (r - i) - r := by have := key.1 hc; omega
    simp only [hc, hj, ↓reduceIte]
  · have hj : ¬j < IsCardLePred124 η β r h₀ x.1 k + (r - i) - r := by intro hj; exact hc (key.2 (by omega))
    simp only [hc, hj, ↓reduceIte]

theorem combinatorics_graph_prop_lem_932 {η β : ℝ} {r h₀ : ℕ} {x : Fin (convexMeasureDef_68 β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (coeff_ne_zero_of_val_lem : IsCardLePred124 η β r h₀ x k ≠ 0) : IsExpLePred8 1 η β k := by
  unfold IsCardLePred124 at coeff_ne_zero_of_val_lem
  obtain ⟨ν, hν⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem)
  rw [Finset.mem_filter] at hν
  refine exp_le_lem_512 (r := r) (l := (x.1 : ℕ)) (ν := ν) fun h0 => ?_
  rw [h0, mul_zero] at hν
  exact absurd hν.2 (not_le.mpr (by positivity))

theorem exp_le_lem_336 (r : ℕ) : convexMeasureDef_68 (1 / 20) r = 1200 * r := by
  unfold convexMeasureDef_68
  rw [show 60 * (r : ℝ) / (1 / 20) = ((1200 * r : ℕ) : ℝ) by push_cast; ring]
  exact Nat.ceil_natCast _

theorem combinatorics_graph_le_of_exp_lem_2 {η : ℝ} (hη : 0 < η) {r l : ℕ} (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 3 * r) {ν : ℕ}
    (hν : (ν : ℝ) < r / 500) {k : ℤ} (schemes_curves_mem_lem_272 : 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η))
    (core_arithmetic_eq_lem_1694 : Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400)) :
    (1 : ℝ) / 1400 ≤ (CoreArithmeticNs3006 1 η (1 / 20) r l ν k : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_le_hyp_916 : Real.exp (k * η) ≤ Real.exp ((k + 1) * η) := Real.exp_le_exp.mpr (by nlinarith)
  have h_integrable_hyp_130 : IsExpLePred8 1 η (1 / 20) k := by
    unfold IsExpLePred8 convexMeasureDef_756 polynomial_rings_eq_lem_5404
    constructor <;> norm_num at schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 ⊢ <;> linarith
  have h_eq_hyp_9204 : (ν : ℝ) / r < 1 / 500 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h_lt_hyp_468 : (0 : ℝ) ≤ (ν : ℝ) / r := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hb : max 0 (1 - (ν : ℝ) / r) = 1 - (ν : ℝ) / r := max_eq_right (by linarith)
  set b := 1 - (ν : ℝ) / r with h_step_hyp_47810
  have hb1 : 998 / 1000 ≤ b := by linarith
  have hb2 : b ≤ 1 := by linarith
  have hR : ((convexMeasureDef_68 (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [exp_le_lem_336]; push_cast; ring
  have hρ : ((convexMeasureDef_276 (1 / 20) r : ℕ) : ℝ) = 1202 * r := by
    simp only [convexMeasureDef_276, exp_le_lem_336]; push_cast; ring
  have hθ : IsNormLtPred4 (1 / 20) r = (2 - 1 / 20 / 2) * (1200 * r) / (3 * (1202 * r)) := by
    unfold IsNormLtPred4; rw [hR, hρ]
  set μ := polynomial_rings_eq_lem_5404 1 η k with h_step_hyp_22160
  have hμ1 : 13965 / 10000 ≤ μ := by simp only [h_step_hyp_22160, polynomial_rings_eq_lem_5404]; norm_num at schemes_curves_mem_lem_272 ⊢; linarith
  have h_le_hyp_15306 : μ ≤ 14035 / 10000 := by simp only [h_step_hyp_22160, polynomial_rings_eq_lem_5404]; norm_num at core_arithmetic_eq_lem_1694 ⊢; linarith
  have hG : 138 / 100 ≤ 6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ := by
    rcases min_cases (7 / 5 * 1 * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hG' : 138 / 100 ≤ max 0 (6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ) :=
    hG.trans (le_max_right _ _)
  have h_finrank_lt_hyp_28 : (0 : ℝ) < r := by linarith
  have zmodDef_48 : (1 : ℝ) / 1400 ≤ convexMeasureDef_574 1 (1 / 20) r b (r * b) l μ - IsNormLtPred4 (1 / 20) r := by
    rw [hθ]
    unfold convexMeasureDef_574 convexMeasureDef_756
    rw [hR, hρ]
    have h_eq_hyp_7670 := mul_le_mul_of_nonneg_right hG' (by linarith : (0 : ℝ) ≤ 1200 * r / 2 - l)
    have core_arithmetic_eq_lem_22782 : 998 / 1000 * (r : ℝ) ≤ r * b := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have e1 : (2 - 1 / 20 / 2) * (1200 * (r : ℝ)) / (3 * (1202 * r)) = 79 * 400 / (40 * 1202) := by
      field_simp; ring
    rw [e1]
    nlinarith
  unfold CoreArithmeticNs3006
  simp only [h_integrable_hyp_130, ↓reduceIte]
  rw [hb, Real.coe_toNNReal _ (by linarith)]
  exact zmodDef_48

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
