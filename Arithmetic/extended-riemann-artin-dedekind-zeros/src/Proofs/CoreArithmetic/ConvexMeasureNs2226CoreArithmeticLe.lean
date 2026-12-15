module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226

open ArtinDedekindLSeries.CutOutInWeight

def IsCoreArithmeticLePred306 (η : ℝ) (r : ℕ) (k₀ : ℤ) : AbelianHeightsNs136 := fun j k =>
  if (k₀ ≤ k ∧ k < logDef_50 η) ∧ j < r then 1 else 0

theorem abs_lt_lem_306 (η : ℝ) (r : ℕ) (k₀ : ℤ) : (IsCoreArithmeticLePred306 η r k₀).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · intro i j hij
    simp only [IsCoreArithmeticLePred306]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (lt_of_le_of_lt hij h1.2) (by omega)
  · simp only [IsCoreArithmeticLePred306]; split_ifs <;> simp
  · simp only [IsCoreArithmeticLePred306]; split_ifs with h
    · omega
    · rfl
  · simp only [IsCoreArithmeticLePred306] at hjk
    split_ifs at hjk with h
    · exact h.1
    · exact absurd rfl hjk

theorem core_arithmetic_prop_lem_2998 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hk : k₀ ≤ 0) (hr : 1 ≤ r) (hη : 0 < η)
    (x : ArtinGaloisNs1314 Φ β r) (j : ℕ) (k : ℤ) : convexMeasureDef_690 (β := β) h η k₀ x j k ≤ IsCoreArithmeticLePred306 η r k₀ j k := by
  have hρ : (0 : ℝ≥0) < (convexMeasureDef_276 β r : ℝ≥0) := by
    have : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast this
  set ω := CoreArithmeticNs130.primePrimeDef_36 r η k₀ (x.1.2 : ℕ) with hω
  have tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : ∀ i j k, r ≤ j → CoreArithmeticNs130.artinGaloisDef_26 r i j k = 0 := by
    intro i j k hj
    simp only [CoreArithmeticNs130.artinGaloisDef_26, Real.toNNReal_eq_zero, sub_nonpos]
    rw [le_div_iff₀ (by exact_mod_cast hr)]
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hom1 : ∀ i j k, CoreArithmeticNs130.artinGaloisDef_26 r i j k ≤ 1 := by
    intro i j k
    simp only [CoreArithmeticNs130.artinGaloisDef_26]
    rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  have h_eq_hyp_6882 : ω j k ≤ 1 := by
    simp only [hω, CoreArithmeticNs130.primePrimeDef_36]
    split_ifs
    · exact hom1 _ _ _
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  have h_step_hyp_2520 : (¬ (k₀ ≤ k ∧ k < logDef_50 η) ∨ r ≤ j) → ω j k = 0 := by
    intro hc
    simp only [hω, CoreArithmeticNs130.primePrimeDef_36]
    split_ifs with h1 h2 h3
    · rcases hc with hc | hc
      · exact absurd ⟨hk.trans h1.1, h1.2⟩ hc
      · exact tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 _ _ _ hc
    · rcases hc with hc | hc
      · exact absurd ⟨h2.1, h2.2.trans_le (Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le))⟩ hc
      · omega
    · rfl
    · rfl
  simp only [convexMeasureDef_690, ConvexMeasureNs398, IsCoreArithmeticLePred306]
  split_ifs with hw
  · rw [div_le_one hρ]
    have hb : IsConvexMeasureLtPred50 h η β r k₀ ω j k ≤ 1 := by
      simp only [IsConvexMeasureLtPred50]; split_ifs
      · exact h_eq_hyp_6882
      · exact le_rfl
      · exact zero_le_one
      · exact zero_le_one
    have hc : mvpoly_poly_eq_lem_1628 h η β r k₀ ω j k ≤ 2 * r := by
      simp only [mvpoly_poly_eq_lem_1628]; split_ifs
      · calc (r : ℝ≥0) * ω j k ≤ r * 1 := mul_le_mul_of_nonneg_left h_eq_hyp_6882 (by positivity)
          _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) one_le_two
      · push_cast [Nat.cast_sub (by omega : j ≤ 2 * r)]
        exact tsub_le_self
      · exact bot_le
      · exact bot_le
    calc ((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * IsConvexMeasureLtPred50 h η β r k₀ ω j k + mvpoly_poly_eq_lem_1628 h η β r k₀ ω j k
        ≤ ((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * 1 + 2 * r := add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc
      _ ≤ (convexMeasureDef_276 β r : ℝ≥0) := by
        rw [mul_one]
        have : convexMeasureDef_68 β r - (x.2 : ℕ) + 2 * r ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
        exact_mod_cast this
  · have h0 : ω j k = 0 := h_step_hyp_2520 (by by_contra hc; push Not at hc; exact hw ⟨hc.1, hc.2⟩)
    have hb : IsConvexMeasureLtPred50 h η β r k₀ ω j k = 0 := by
      simp only [IsConvexMeasureLtPred50]; split_ifs with h1 h2 h3 <;> first | exact h0 | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    have hc : mvpoly_poly_eq_lem_1628 h η β r k₀ ω j k = 0 := by
      simp only [mvpoly_poly_eq_lem_1628]; split_ifs with h1 h2 h3 <;> first | (rw [h0, mul_zero]) | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    rw [hb, hc, mul_zero, zero_add, zero_div]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226
