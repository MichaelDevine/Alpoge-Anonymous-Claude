module
public import Proofs.Measure.MeasurableMeasureMatrix22
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasurableMeasureZmodLe25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone.AuxNs6610 aux_sym_9833.AuxNs2231

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

private theorem nnreal_lem : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem of_measurable_nnreal_lem_7 {f x y : ℝ → ℝ≥0} (θ : ℝ≥0) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f - θ • x)) (aux_sym_9833.aux_sym_23 p y) + θ * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p x) (aux_sym_9833.aux_sym_23 p y) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p y) := by
  have hd : Measurable (f - θ • x) := hf.sub (hx.const_smul θ)
  have hdb : ∃ B : ℝ≥0, ∀ μ, (f - θ • x) μ ≤ B := by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have aux_sym_7635 := aux_lem_509 (p := p) (of_measurable_nnreal_lem_3 (p := p) hd hdb).1 (of_measurable_nnreal_lem_3 (p := p) hy hyb).1
  have aux_sym_4725 := aux_lem_509 (p := p) (of_measurable_nnreal_lem_3 (p := p) hx hxb).1 (of_measurable_nnreal_lem_3 (p := p) hy hyb).1
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul, ← integral_add aux_sym_7635 (aux_sym_4725.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
private theorem indicator_eq_lem_11 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (U.indicator 1)) (aux_sym_9833.aux_sym_23 p (aux_sym_9676 U)) = integralPrimeNnrealDef_3 p (aux_sym_9676 U) := by
  unfold integralPrimeNnrealDef integralPrimeNnrealDef_3
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [aux_sym_9833.aux_sym_23, aux_sym_9676, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [aux_sym_9833.aux_sym_23, aux_sym_9676, Set.indicator_of_notMem hμ]


theorem card_le_of_measurable_zmod_lem_7 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (aux_sym_9763 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (aux_sym_6778 : ∀ μ ∈ U, t ≤ r μ) :
    m * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p r) (aux_sym_9676 U) + t * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodPrimeNnrealDef_6 S n (auxDef_5939 n r) L) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  classical
  have h_step_14446 := AuxNs6901.aux_lem_10183 hE hF
  have hL : AuxNs2909 L := AuxNs2909.aux_decl_90 h_step_14446
  have hL' : AuxNs2909 L' := AuxNs2909.snd h_step_14446
  have hgm : Measurable (aux_sym_9676 U) := (measurable_real_toNNReal).indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, aux_sym_9676 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_step_52389 hμ).2
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]⟩
  have h_step_22576 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ => by
    by_cases hμ : μ ∈ U
    · simpa [hμ] using aux_sym_6778 μ hμ
    · simp [hμ]
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with h_step_14440
  have hdm : Measurable d := hr.sub (h_step_22576.const_smul t)
  have hdb : ∃ B : ℝ≥0, ∀ μ, d μ ≤ B := by
    obtain ⟨B, hB⟩ := aux_sym_9763
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have hx := of_measurable_nnreal_lem_30 (n := n) h_step_22576 h1b
  have hxt : AuxNs5949 n (t • auxDef_5939 n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i => (hm' i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    · simp [hz i hi]
  have hd := of_measurable_nnreal_lem_30 (n := n) hdm hdb
  have hsplit : auxDef_5939 n r = t • auxDef_5939 n (U.indicator 1) + auxDef_5939 n d := by
    funext i μ
    simp only [auxDef_5939, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [h_step_14440, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le (hle μ)]
    · simp
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) i μ ≤ auxDef_5939 (m + 1) (aux_sym_9676 U) i μ ∧
      auxDef_5939 (m + 1) (aux_sym_9676 U) (i + 1) μ ≤ auxDef_5939 m (aux_sym_9676 U) i μ := by
    intro i μ _
    simp only [auxDef_5939]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have h_step_12352 : ∀ w, (m : ℝ) * (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p r) (aux_sym_9676 U) - t * integralPrimeNnrealDef_3 p (aux_sym_9676 U)) ≤
      aux_sym_6129 (zmodPrimeNnrealDef_6 S n (auxDef_5939 n d) L)
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) := by
    intro w
    have h := finset_sum_le_of_zmod_lem_6 S hd nnreal_lem hb he hint hE hF w
    rw [aux_eq_zero_lem_1251 S hL', aux_sym_4274, add_zero] at h
    have hz : ∀ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (auxDef_5939 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i))
        (aux_sym_9833.aux_sym_23 p (auxDef_5939 (m + 1) (aux_sym_9676 U) i - auxDef_5939 m (aux_sym_9676 U) i)) = 0 := by
      intro i _
      have h0 : auxDef_5939 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, aux_eq_zero_lem_511, eq_of_nnreal_lem_391, eq_zero_of_nnreal_lem_33]
    rw [Finset.sum_eq_zero hz, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hsub := of_measurable_nnreal_lem_7 (p := p) t hr aux_sym_9763 h_step_22576 h1b hgm hgb hle
    rw [indicator_eq_lem_11 hUI, aux_eq_lem_9424 hUI] at hsub
    unfold aux_decl_156
    have hs : ∀ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (auxDef_5939 n d i)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 m (aux_sym_9676 U) i)) =
        if i < m then integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p d) (aux_sym_9676 U) else 0 := by
      intro i hi
      have aux_sym_7472 : i < n := Finset.mem_range.1 hi
      simp only [auxDef_5939, aux_sym_7472, ite_true]
      split_ifs
      · rw [aux_eq_lem_9424 hUI]
      · rw [aux_eq_zero_lem_511, eq_zero_of_nnreal_lem_33]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range, h_step_14440]
    rw [← hsub]
    ring
  set ξ := zmodNnrealFinsetDef S n N U m E₁ E₂ with h_step_39748
  have h_step_7190 : 0 < N.card := by omega
  have aux_sym_6804 : (0 : ℝ) < N.card := by exact_mod_cast h_step_7190
  have hsum : (N.card : ℝ) * ((m : ℝ) * (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p r) (aux_sym_9676 U) - t * integralPrimeNnrealDef_3 p (aux_sym_9676 U))) ≤
      ∑ w ∈ N, aux_sym_6129 (zmodPrimeNnrealDef_6 S n (auxDef_5939 n d) L)
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => aux_sym_6129 (zmodPrimeNnrealDef_6 S n (auxDef_5939 n d) L)
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w)) _ (fun w _ => h_step_12352 w)
    simpa [nsmul_eq_mul] using h
  have hgen := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (zmodPrimeNnrealDef_6 S n (auxDef_5939 n d) L)
  have h_step_41060 : (m : ℝ) * (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p r) (aux_sym_9676 U) - t * integralPrimeNnrealDef_3 p (aux_sym_9676 U)) ≤
      aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodPrimeNnrealDef_6 S n (auxDef_5939 n d) L)) ξ := by
    have h2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((m : ℝ) * (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p r) (aux_sym_9676 U) - t * integralPrimeNnrealDef_3 p (aux_sym_9676 U)))) ≤
        (N.card : ℝ)⁻¹ * ∑ w ∈ N, aux_sym_6129 (zmodPrimeNnrealDef_6 S n (auxDef_5939 n d) L)
          (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr aux_sym_6804).le
    rw [← mul_assoc, inv_mul_cancel₀ aux_sym_6804.ne', one_mul] at h2
    exact h2.trans hgen
  have h_step_20283 := aux_sym_9833.AuxNs2231.card_indicator_le_of_measurable_lem S hW hU hUI hlo h_step_52389 hm hk hE aux_sym_6589 hF ht
  have aux_sym_903 := AuxNs4528.aux_le_lem_10053 ξ (aux_sym_138 (K := aux_sym_7932 p) p v) (t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L)
    (zmodPrimeNnrealDef_6 S n (auxDef_5939 n d) L)
  rw [hsplit, aux_eq_lem_14879 S hxt hd hL, aux_lem_17964 S hx t hL]
  nlinarith [aux_sym_903, h_step_41060, h_step_20283]

end aux_sym_9833.Cone
