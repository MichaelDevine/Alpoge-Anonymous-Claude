module

public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLe
import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

variable {K : Type} [Field K] [Infinite K] {W : ConvexMeasureNs210 K}

theorem convex_measure_le_lem_1838 (L : ConvexMeasureNs832 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ)
    (g : convexMeasureDef_312) {z z' : ι → W.M.F} {ξ val_fld_48 : FilteredRingGrading L.S} (h : L.ConvexMeasureNs24 ν ϑ z ξ) (h' : L.ConvexMeasureNs24 ν ϑ z' val_fld_48) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, CoreArithmeticNs48 ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, ConvexMeasureExactNs (z i) R) (c : K) :
    dist (g • L.artin_galois_eventually_lem_124 c ξ) (L.artin_galois_eventually_lem_124 c val_fld_48) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := ConvexMeasureNs1308.convex_measure_eq_lem_5202 L g
  obtain ⟨ζ, hζ, -⟩ := L.core_arithmetic_exists_of_closed_abs_lem hν pos hR hπ (fun i => g • z i) fun i => (convex_measure_prop_lem_1528 (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ val_fld_2606 h hζ]
  exact (L.convex_measure_iff_lem_216 c ζ val_fld_48).trans ((hζ.IsSumZmodLePred8 h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem convex_measure_prop_lem_488 (L : ConvexMeasureNs832 W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ)
    {Z : towerBound → Γ} {z : ι → W.M.F} (hz : ∀ i, ConvexMeasureConeNs2 Z (z i)) {ξ : FilteredRingGrading L.S} (h : L.ConvexMeasureNs24 ν ϑ z ξ) (c : K) :
    ConvexMeasureConeNs2 Z (L.artin_galois_eventually_lem_124 c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := ConvexMeasureNs1308.convex_measure_eq_lem_5202 L g
  rw [← ev, ← push ν ϑ z ξ ξ val_fld_2606 h (by simpa only [hz _ g hg] using h)]

private theorem convex_measure_le_lem_286 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.convexMeasureDef_126 (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.convexMeasureDef_126 (c + 1) ^ 2 := by
  filter_upwards [convex_measure_eventually_lem_46 20, convex_measure_eventually_lem_42 1, convex_measure_le_lem_3066 64 (14 * c + 6)] with s hl hJ₁ matrix_eq_zero_lem_168
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.convexMeasureDef_126, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.convexMeasureDef_126 (c + 1) ^ 2 := by rw [Sc.convexMeasureDef_126, inv_pow]; field_simp; ring

theorem split (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {K : Type} [Field K] [Infinite K] (W : ConvexMeasureNs210 K) [W.IsDense]
    (L : ConvexMeasureNs832 W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : towerBound → Γ) (Z : towerBound → Δ) (x wittSubspaceDef_1026 z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ h_poly_hyp_58 ξ : FilteredRingGrading L.S),
    CoreArithmeticNs48 ν s.J⁻¹ → s.convexMeasureDef_126 c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → MatrixLinearNs1134 E → Indep E Z →
    (∀ i, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 E (x i) ∧ ConvexMeasureExactNs (wittSubspaceDef_1026 i) R ∧ dist (wittSubspaceDef_1026 i) (x i) ≤ s.convexMeasureDef_126 (c + 1)) → ConvexMeasureConeNs14 x₀ → ConvexMeasureConeNs2 E x₀ →
    (∀ i, ConvexMeasureConeNs2 Z (z i) ∧ ConvexMeasureExactNs (z i) R ∧ norm_integral_eq_of_measurable_lem (z i) ≤ m) →
    ConvexMeasureExactNs χ R → L.integralDef_50 χ ≠ ∞ → ϑ * (L.integralDef_50 χ).toReal ≤ 1 →
    (∀ i, dist (L.artin_galois_eventually_lem_124 (ν i) χ) (x i) ≤ 3) → dist (L.artin_galois_eventually_lem_124 c₀ χ) x₀ ≤ 3 →
    L.ConvexMeasureNs24 ν ϑ z h_poly_hyp_58 → ConvexMeasureExactNs h_poly_hyp_58 R → L.ConvexMeasureNs24 ν ϑ (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ → ConvexMeasureExactNs ξ (2 * R) →
    dist (L.artin_galois_eventually_lem_124 c₀ ξ) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [convex_measure_le_lem_286 c] with s ⟨hl, matrix_eq_zero_lem_168, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x wittSubspaceDef_1026 z x₀ c₀ χ h_poly_hyp_58 ξ
    hν val_fld_2606 hR _ hE hi hx n₀ f₀ hz hχ fin h_step_hyp_60714 sum_ne_zero_of_abs_lem convex_measure_le_lem_3234 h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have h_le_hyp_12898 : 0 ≤ ϑ := le_trans (by unfold Sc.convexMeasureDef_126; positivity) val_fld_2606
  have h_le_hyp_2314 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right val_fld_2606 (by positivity))
    rw [Sc.convexMeasureDef_126, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.convexMeasureDef_126 (c + 1) ≤ 1 / 20 := by
    rw [Sc.convexMeasureDef_126, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact ConvexMeasureNs1308.convex_measure_prop_lem_1170 hν (by positivity) (one_le_pow₀ (by linarith)) h_le_hyp_2314 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin h_step_hyp_60714
    sum_ne_zero_of_abs_lem convex_measure_le_lem_3234 h₀ r₀ (convex_measure_prop_lem_488 L h_le_hyp_12898 (fun i => (hz i).1) h₀) h r

end PlacedTensorLiouville.MatrixLinearNs370
