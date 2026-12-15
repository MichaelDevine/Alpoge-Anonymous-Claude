module

public import Proofs.ConvexMeasure.ScLogCardLe
import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart11

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs832 ConvexMeasureExactNs CoreArithmeticNs48 convex_measure_prop_lem_1528)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (convexMeasureDef_126)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308 (convex_measure_eq_lem_5202 convex_measure_prop_lem_1170)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

variable {K : Type} [Field K] [Infinite K] {W : ConvexMeasureNs210 K}

theorem convex_measure_le_lem_1838 (L : ConvexMeasureNs832 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ}
    (val_fld_2606 : 0 ≤ ϑ) (g : convexMeasureDef_312) {z z' : ι → W.M.F} {ξ val_fld_48 : FilteredRingGrading L.S} (h : L.ConvexMeasureNs24 ν ϑ z ξ)
    (h' : L.ConvexMeasureNs24 ν ϑ z' val_fld_48) {δ : ℝ} (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, CoreArithmeticNs48 ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, ConvexMeasureExactNs (z i) R) (c : K) :
    dist (g • L.artin_galois_eventually_lem_124 c ξ) (L.artin_galois_eventually_lem_124 c val_fld_48) ≤ δ := by
  obtain ⟨π, R, hν, h_le_hyp_12898, hR, h_mem_hyp_4190, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, uniq⟩ := ConvexMeasureNs1308.convex_measure_eq_lem_5202 L g
  obtain ⟨ζ, hζ, -⟩ := L.core_arithmetic_exists_of_closed_abs_lem hν h_le_hyp_12898 hR h_mem_hyp_4190 (fun i => g • z i)
    fun i => (convex_measure_prop_lem_1528 g (δ := 0)).1 (hz i)
  rw [← ev, ← uniq ν ϑ z ξ ζ val_fld_2606 h hζ]
  exact (L.convex_measure_iff_lem_216 c _ _).trans <| (hζ.IsSumZmodLePred8 h').trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => hd i

theorem convex_measure_prop_lem_488 (L : ConvexMeasureNs832 W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ) {Z : towerBound → Γ} {z : ι → W.M.F} (hz : ∀ i, ConvexMeasureConeNs2 Z (z i)) {ξ : FilteredRingGrading L.S}
    (h : L.ConvexMeasureNs24 ν ϑ z ξ) (c : K) : ConvexMeasureConeNs2 Z (L.artin_galois_eventually_lem_124 c ξ) := by
  intro g hg
  obtain ⟨Ψ, ev, -, -, uniq⟩ := ConvexMeasureNs1308.convex_measure_eq_lem_5202 L g
  have e : (fun i => g • z i) = z := funext fun i => hz i g hg
  rw [← ev, ← uniq ν ϑ z ξ ξ val_fld_2606 h (by rwa [e])]

private theorem convex_measure_le_lem_286 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.convexMeasureDef_126 (c + 1) ^ 2 ∧
    16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.convexMeasureDef_126 (c + 1) ^ 2 := by
  filter_upwards [convex_measure_eventually_lem_46 20, convex_measure_le_lem_3066 64 (14 * c + 6)] with s hl matrix_eq_zero_lem_168
  have h_ne_zero_hyp_608 : 0 < s.lam := by linarith
  have hN := Nat.ceil_lt_add_one (by positivity : 0 ≤ s.lam ^ (4 * c + 2))
  have h_lt_hyp_1466 : 0 < s.J := lt_of_lt_of_le (by positivity) matrix_eq_zero_lem_168
  refine ⟨hl, h_lt_hyp_1466, ⌈s.lam ^ (4 * c + 2)⌉₊,
    Nat.ceil_pos.2 (by positivity), ?_, ?_⟩ <;> rw [Sc.convexMeasureDef_126, inv_pow] <;> field_simp
  · rw [show (s.lam ^ c) ^ 2 * (s.lam ^ (c + 1)) ^ 2 = s.lam ^ (4 * c + 2) by ring]
    exact Nat.le_ceil _
  calc _ ≤ 16 * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 * (s.lam ^ (c + 1)) ^ 2 := by
        gcongr; linarith [one_le_pow₀ (n := 4 * c + 2) (by linarith : 1 ≤ s.lam)]
    _ = 64 * s.lam ^ (14 * c + 6) := by ring
    _ ≤ s.J := matrix_eq_zero_lem_168

theorem split (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {K : Type} [Field K] [Infinite K] (W : ConvexMeasureNs210 K)
    [W.IsDense] (L : ConvexMeasureNs832 W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ]
    (ν : ι → K) (ϑ R m : ℝ) (E : towerBound → Γ) (Z : towerBound → Δ) (x wittSubspaceDef_1026 z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K)
    (χ h_poly_hyp_58 ξ : FilteredRingGrading L.S),
    CoreArithmeticNs48 ν s.J⁻¹ → s.convexMeasureDef_126 c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → MatrixLinearNs1134 E → Indep E Z →
    (∀ i, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 E (x i) ∧ ConvexMeasureExactNs (wittSubspaceDef_1026 i) R ∧ dist (wittSubspaceDef_1026 i) (x i) ≤ s.convexMeasureDef_126 (c + 1)) →
    ConvexMeasureConeNs14 x₀ → ConvexMeasureConeNs2 E x₀ → (∀ i, ConvexMeasureConeNs2 Z (z i) ∧ ConvexMeasureExactNs (z i) R ∧ norm_integral_eq_of_measurable_lem (z i) ≤ m) →
    ConvexMeasureExactNs χ R → L.integralDef_50 χ ≠ ∞ → ϑ * (L.integralDef_50 χ).toReal ≤ 1 →
    (∀ i, dist (L.artin_galois_eventually_lem_124 (ν i) χ) (x i) ≤ 3) → dist (L.artin_galois_eventually_lem_124 c₀ χ) x₀ ≤ 3 →
    L.ConvexMeasureNs24 ν ϑ z h_poly_hyp_58 → ConvexMeasureExactNs h_poly_hyp_58 R → L.ConvexMeasureNs24 ν ϑ (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ → ConvexMeasureExactNs ξ (2 * R) →
    dist (L.artin_galois_eventually_lem_124 c₀ ξ) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [convex_measure_le_lem_286 c] with s ⟨hl, matrix_eq_zero_lem_168, N, hN, hκ, hε⟩
  intro K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x wittSubspaceDef_1026 z x₀ c₀ χ h_poly_hyp_58 ξ hν val_fld_2606 hR hm hE hi hx n₀ f₀ hz hχ fin
    h_step_hyp_60714 sum_ne_zero_of_abs_lem convex_measure_le_lem_3234 h₀ r₀ h r
  have h_ne_zero_hyp_608 : 0 < s.lam := by linarith
  have one : s.convexMeasureDef_126 c * s.lam ^ c = 1 := by rw [Sc.convexMeasureDef_126, ← mul_pow, inv_mul_cancel₀ h_ne_zero_hyp_608.ne', one_pow]
  refine ConvexMeasureNs1308.convex_measure_prop_lem_1170 hν (inv_nonneg.2 matrix_eq_zero_lem_168.le) (one_le_pow₀ (by linarith))
    (one.symm.le.trans (mul_le_mul_of_nonneg_right val_fld_2606 (pow_nonneg h_ne_zero_hyp_608.le c))) hR ?_ hN hκ hε hE hi
    hx n₀ f₀ hz hχ fin h_step_hyp_60714 sum_ne_zero_of_abs_lem convex_measure_le_lem_3234 h₀ r₀
    (convex_measure_prop_lem_488 L ((pow_nonneg (inv_nonneg.2 h_ne_zero_hyp_608.le) c).trans val_fld_2606) (fun i => (hz i).1) h₀) h r
  rw [Sc.convexMeasureDef_126, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h_ne_zero_hyp_608.ne', one_pow, one_mul, one_div]
  exact inv_anti₀ (by norm_num) hl

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
