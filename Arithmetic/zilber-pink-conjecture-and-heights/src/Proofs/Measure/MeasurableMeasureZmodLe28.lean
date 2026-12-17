module
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasurePrimeEventuallyEq4
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureMatrixEq10
public import Proofs.Measure.MeasurableMeasureMatrix22
public import Proofs.Measure.MeasurableMeasureZmod57

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033
open aux_sym_9833.Cone.AuxNs6610

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem card_le_of_measurable_zmod_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (aux_sym_9763 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (aux_sym_6778 : ∀ μ ∈ U, t ≤ r μ) :
    m * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p r) (aux_sym_9676 U) + t * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodPrimeNnrealDef_6 S n (auxDef_5939 n r) L) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  exact card_le_of_measurable_zmod_lem_7 S hW hU hUI hlo h_step_52389 hm hk hE aux_sym_6589 hF hr aux_sym_9763 ht aux_sym_6778

theorem card_le_of_measurable_zmod_lem_4 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (h_step_13206 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    aux_decl_156 p n a (auxDef_5939 m (aux_sym_9676 U)) + aux_decl_156 p n c (auxDef_5939 (m + 1) (aux_sym_9676 U)) +
        θ * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L') (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  classical
  set ξ := zmodNnrealFinsetDef S n N U m E₁ E₂ with h_step_39748
  set κ := integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) with h_step_27772
  set Φ := fun w => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w with h_step_8332
  set u := zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_step_37092
  set aux_sym_5108 := zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ) L ⊞₂
    zmodPrimeNnrealDef_6 S n (fun i μ => c i μ - θ * auxDef_5939 m (aux_sym_9676 U) i μ) L' with h_step_48405
  set G := aux_decl_156 p n a (auxDef_5939 m (aux_sym_9676 U)) + aux_decl_156 p n c (auxDef_5939 (m + 1) (aux_sym_9676 U)) with h_step_15761
  have h_step_7190 : 0 < N.card := by omega
  have aux_sym_6804 : (0 : ℝ) < N.card := by exact_mod_cast h_step_7190
  have hε0 : (0 : ℝ) < (N.card : ℝ)⁻¹ := inv_pos.mpr aux_sym_6804
  have aux_sym_3785 : (N.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have h_step_18868 : 0 ≤ κ := by
    rw [h_step_27772]
    exact integral_nonneg fun μ => by positivity
  have hsplit := of_measurable_lem_48 S hW hU hUI hm hk hE hF ha hc hac hθ h_step_13206
  have aux_sym_903 := AuxNs4528.aux_le_lem_10053 (ξ := ξ) (s := aux_sym_138 (K := aux_sym_7932 p) p v) (z := θ • Φ v) (z' := aux_sym_5108)
  have hlip := AuxNs4528.dist_le_lem_345 (ξ := ξ) (s := aux_sym_138 (K := aux_sym_7932 p) p v) (z := θ • u) (z' := θ • Φ v)
  have h_step_23817 := nnreal_card_le_of_measurable_lem_4 S hW hU hUI hm hk hE aux_sym_6589 θ hθ
  have hgen := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE aux_sym_5108
  have h_step_14260 := card_eq_of_measurable_lem_2 S hW hU hUI hm hk hE
  have h_step_11712 := dist_nnreal_le_of_measurable_lem S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left h_step_11712 θ.2
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, aux_sym_6129 aux_sym_5108 (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => aux_sym_6129 aux_sym_5108 (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw => le_of_measurable_zmod_lem_2 S hW hU hUI hm hk hE hF ha hc hac hθ h_step_13206 (fun h => aux_sym_6589 (h ▸ hw)))
    simpa [nsmul_eq_mul] using h
  have h_step_41060 : G - 2 * θ * m * κ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ aux_sym_5108) ξ := by
    have : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * (G - 2 * θ * m * κ)) ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, aux_sym_6129 aux_sym_5108 (Φ w) :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ aux_sym_6804.ne', one_mul] at this
    exact this.trans hgen
  set r := aux_sym_2804 ξ with h_step_19755
  have hr0 : 0 ≤ r := dist_nonneg
  set s := √κ with h_step_2211
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt h_step_18868
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set ε := (N.card : ℝ)⁻¹ with h_step_14735
  have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
  have hr : r ≤ ((n : ℝ) + ε) * s := by
    have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
      rw [h_step_14260, mul_pow, hss]
      exact mul_le_mul_of_nonneg_right hX h_step_18868
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  have h_step_7688 : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [h_step_14260]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      rw [← hss]; ring
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg h_step_54337 (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hs0))
    linarith [key, this]
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith [aux_sym_903, hlip, h_step_23817, h_step_41060, h_step_7688, hdr]

end aux_sym_9833.Cone
