module
public import Proofs.Measure.MeasurableMeasureMatrixEq9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs2231
open aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone.AuxNs6610

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}


theorem card_indicator_le_of_measurable_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ}
    (hlo : 0 < lo) (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne t 0 with rfl | aux_sym_9449
  · simp [AuxNs4528.aux_eq_zero_lem_1836]
  have h_step_12154 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr aux_sym_9449
  have hhi : 0 < hi := h_step_12154.trans_le ht
  set ξ := zmodNnrealFinsetDef S n N U m E₁ E₂ with h_step_39748
  set ε : ℝ := (N.card : ℝ)⁻¹ with h_step_14735
  set ℓ := integralPrimeNnrealDef_3 p (aux_sym_9676 U) with h_step_46911
  set κ := integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) with h_step_27772
  have aux_sym_6804 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hε0 : 0 < ε := inv_pos.mpr aux_sym_6804
  have aux_sym_3785 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hgm : Measurable (aux_sym_9676 U) := (measurable_real_toNNReal).indicator hU
  have h_step_2978 : ∀ μ, (aux_sym_9676 U μ : ℝ) ≤ hi := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ, Real.coe_toNNReal']
      exact max_le (h_step_52389 hμ).2 hhi.le
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ, hhi.le]
  have hgb : ∃ B : ℝ≥0, ∀ μ, aux_sym_9676 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hhi.le]; exact h_step_2978 μ⟩
  have h_step_12339 : aux_sym_5666 p (aux_sym_9676 U) := by
    have h := (of_measurable_nnreal_lem_3 (p := p) hgm hgb).1
    rwa [aux_eq_lem_9424 hUI] at h
  have h_step_11996 : ∀ μ, lo * (aux_sym_9676 U μ : ℝ) ≤ (aux_sym_9676 U μ : ℝ) * aux_sym_9676 U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (aux_sym_9676 U μ : ℝ) = μ := by
        simp only [aux_sym_9676, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        exact max_eq_left (hlo.le.trans (h_step_52389 hμ).1)
      rw [h1]
      exact mul_le_mul_of_nonneg_right (h_step_52389 hμ).1 (hlo.le.trans (h_step_52389 hμ).1)
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
  have h_step_53625 : κ ≤ hi * ℓ := by
    rw [h_step_27772, h_step_46911]
    unfold integralPrimeNnrealDef integralPrimeNnrealDef_3
    rw [← integral_const_mul]
    exact integral_mono (aux_lem_509 h_step_12339 h_step_12339) ((aux_lem_23691 h_step_12339).const_mul hi) fun μ =>
      mul_le_mul_of_nonneg_right (h_step_2978 μ) (NNReal.coe_nonneg _)
  have h_step_11201 : lo * ℓ ≤ κ := by
    rw [h_step_27772, h_step_46911]
    unfold integralPrimeNnrealDef integralPrimeNnrealDef_3
    rw [← integral_const_mul]
    exact integral_mono ((aux_lem_23691 h_step_12339).const_mul lo) (aux_lem_509 h_step_12339 h_step_12339) h_step_11996
  have h_step_6812 : 0 ≤ ℓ := by
    rw [h_step_46911]
    unfold integralPrimeNnrealDef_3
    exact integral_nonneg fun μ => NNReal.coe_nonneg _
  set θ : ℝ≥0 := t / hi.toNNReal with h_step_34178
  have h_step_44547 : (hi.toNNReal : ℝ) = hi := Real.coe_toNNReal _ hhi.le
  have h_step_14683 : (θ : ℝ) = t / hi := by rw [h_step_34178, NNReal.coe_div, h_step_44547]
  have h_step_21041 : (θ : ℝ) * hi = t := by rw [h_step_14683]; field_simp
  have h_step_37396 : θ ≤ 1 := by
    have h : (θ : ℝ) ≤ 1 := by rw [h_step_14683, div_le_one hhi]; exact ht
    exact_mod_cast h
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  have h_step_43532 := of_measurable_nnreal_lem_12 hW hU hUI hm aux_sym_3785 (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have h_step_14446 := AuxNs6901.aux_lem_10183 hE hF
  have hL' : AuxNs2909 L' := AuxNs2909.snd h_step_14446
  have h_step_55675 := of_zmod_lem_123 hF
  have h_step_42243 : aux_sym_9833.Cone.aux_sym_127 p n (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold aux_sym_9833.Cone.aux_sym_127
    rw [aux_sym_9833.MeasurableMeasureNs77.finset_sum_lem_17 hm _ ℓ (ε * ℓ)]
    · ring
    · intro i
      simp only [nnrealDef_76]
      split_ifs with h1 h2
      · rw [aux_eq_lem_9424 hUI]
      · rw [eq_of_nnreal_lem_553 hUI, eq_of_nnreal_lem_475, h_step_14735, h_step_46911]
        push_cast
        ring
      · rw [aux_eq_zero_lem_511]
        unfold integralPrimeNnrealDef_3
        simp
  set y' := θ • zmodPrimeNnrealDef_6 S n (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) L' with h_step_7367
  set z := t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L with h_step_4499
  have h_step_7159 : (hi.toNNReal : ℝ) * aux_sym_6129 (aux_sym_9505 W L') y' = t * ((m + ε) * ℓ) := by
    rw [h_step_7367, eq_of_nnreal_lem_359, aux_eq_lem_10408 S h_step_43532 hL', h_step_42243, h_step_44547, ← h_step_21041]
    ring
  have h_step_14260 := card_eq_of_measurable_lem_2 S hW hU hUI hm hk hE
  have key : ∀ M : ℕ, 1 ≤ M → θ * aux_sym_2804 ξ ^ 2 - t * ((m + ε) * ℓ) - aux_sym_2804 y' * aux_sym_2804 ξ / √(M : ℝ) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, h_step_18853, h_step_44086⟩ := aux_lem_31689 (Fin M → ZMod (p ^ n)) I
    have h_step_45450 := aux_sym_1069.aux_sym_10659 h_step_44086
    have hind : Indep (aux_sym_352 E₁ E₂) Z := of_finset_lem_76 hI h_step_45450 hIJ
    have hT : AuxNs2909 (aux_sym_352 (aux_sym_352 E₁ E₂) Z) := aux_sym_3104.2 ⟨hE, h_step_18853, hind⟩
    set h_step_31493 := zmodNnrealFinsetDef_20 S n N U m E₁ E₂ hi.toNNReal Z with h_step_5070
    have heq := eq_of_measurable_zmod_lem_2 S hW hU hUI hm hk hE hi.toNNReal h_step_18853 h_step_44086 hI hIJ (N := N)
    have s0 : θ * aux_sym_2804 ξ ^ 2 ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v)
        (θ • zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) h_step_31493 := by
      set u := zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_step_37092
      set Φ' : OnePoint (aux_sym_7932 p) → W.M.F := fun w => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂
        (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w) with h_step_43071
      have h_step_26704 : ξ = (N.card : ℝ≥0)⁻¹ • aux_sym_48 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) Φ' := rfl
      have aux_sym_6142 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
      have h2 : 2 ≤ (N.map (aux_sym_138 (K := aux_sym_7932 p) p)).card := by rw [Finset.card_map]; omega
      have hs : aux_sym_138 (K := aux_sym_7932 p) p v ∉ N.map (aux_sym_138 (K := aux_sym_7932 p) p) := by
        rw [Finset.mem_map' ]; exact aux_sym_6589
      have h_step_33380 : θ ≠ 0 := by
        intro h0
        have : (θ : ℝ) * hi = 0 := by rw [h0]; simp
        rw [h_step_21041] at this
        exact aux_sym_9449 (by exact_mod_cast this)
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast h_step_37396)
      have h_step_29071 : ((N.map (aux_sym_138 (K := aux_sym_7932 p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]; linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero aux_sym_6142 h_step_33380
      have hct := le_of_nnreal_card_lem p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) h_step_29071 h0 h_step_31493
      have h_step_23817 : aux_sym_10283 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) Φ' (aux_sym_138 (K := aux_sym_7932 p) p v) =
          (N.card : ℝ≥0) • u := nnreal_card_of_measurable_lem S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ aux_sym_6142]
      rw [h_step_23817, e1] at hct
      refine le_trans ?_ hct
      have hb' := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
      have aux_sym_7719 := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
      have hpos : 0 ≤ aux_sym_6129 (zmodNnrealFinsetDef S n N U m E₁ E₂) (AuxNs4528.aux_sym_2745 _ (hi.toNNReal • aux_sym_9505 W Z)) := by
        rw [aux_sym_876]
        have hg := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (hi.toNNReal • aux_sym_9505 W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr aux_sym_6804).le
          (Finset.sum_nonneg fun w _ => le_of_zmod_nnreal_lem_4 S h_step_18853.1 _ hb' aux_sym_7719 hE w)
      have aux_sym_903 := aux_lem_27896 (zmodNnrealFinsetDef S n N U m E₁ E₂) (zmodNnrealFinsetDef S n N U m E₁ E₂)
        (AuxNs4528.aux_sym_2745 _ (hi.toNNReal • aux_sym_9505 W Z))
      rw [aux_sym_2604, ← heq] at aux_sym_903
      have aux_sym_8976 : aux_sym_2804 ξ ^ 2 ≤ aux_sym_6129 ξ h_step_31493 := by
        have h := aux_sym_903
        linarith
      have hip : aux_sym_6129 (aux_sym_48 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) Φ') h_step_31493 = N.card * aux_sym_6129 ξ h_step_31493 := by
        rw [h_step_26704, aux_sym_1725]
        push_cast
        field_simp
      rw [hip]
      have h_step_54769 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr h_step_33380
      have hd : (((N.card : ℝ≥0) / θ : ℝ≥0) : ℝ) = (N.card : ℝ) / (θ : ℝ) := by
        rw [NNReal.coe_div]
        norm_cast
      rw [hd, show (N.card : ℝ) * aux_sym_6129 ξ h_step_31493 / ((N.card : ℝ) / (θ : ℝ)) = θ * aux_sym_6129 ξ h_step_31493 by
        field_simp]
      exact mul_le_mul_of_nonneg_left aux_sym_8976 h_step_54769.le
    have s1 := nnreal_card_le_of_measurable_lem_3 S hW hU hUI h_step_52389 hm hk hE hF h_step_21041 hT.1
      (fun ω ω' h => h_step_55675.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => h_step_55675.2 ω ω' (congrArg Prod.fst h)) h_step_31493
      (of_measurable_zmod_lem S hW hU hUI hm hE hi.toNNReal hT)
    have s2 := dist_nnreal_le_of_measurable_lem_2 S hW hU hUI hlo h_step_52389 hm hk hE hF t θ hM h_step_18853 h_step_44086 hI hIJ
    have aux_sym_7098 := indicator_le_of_measurable_zmod_lem S hW hU hUI hm hk hE aux_sym_6589 hF hi.toNNReal t h_step_18853 h_step_44086 hI hIJ
    have hdist : dist h_step_31493 (AuxNs4528.aux_sym_2745 _ (hi.toNNReal • aux_sym_9505 W Z)) ≤ aux_sym_2804 ξ := by
      rw [h_step_5070, heq]
      have h := aux_sym_10020.dist_lem_19 ξ (AuxNs4528.aux_sym_2745 _ (hi.toNNReal • aux_sym_9505 W Z)) 0 (AuxNs4528.aux_sym_2745 _ (hi.toNNReal • aux_sym_9505 W Z))
      rw [aux_sym_3680, dist_self, add_zero] at h
      exact h.trans (le_of_eq rfl)
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : aux_sym_2804 y' * dist h_step_31493 (AuxNs4528.aux_sym_2745 _ (hi.toNNReal • aux_sym_9505 W Z)) / √(M : ℝ) ≤ aux_sym_2804 y' * aux_sym_2804 ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (aux_sym_6881 _)) hsq.le
    rw [← h_step_7159]
    linarith
  have hA : θ * aux_sym_2804 ξ ^ 2 - t * ((m + ε) * ℓ) ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) z ξ := by
    have aux_sym_9176 : 0 ≤ aux_sym_2804 y' * aux_sym_2804 ξ := mul_nonneg (aux_sym_6881 _) (aux_sym_6881 _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((aux_sym_2804 y' * aux_sym_2804 ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : aux_sym_2804 y' * aux_sym_2804 ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg aux_sym_9176 hδ.le)]
      push_cast
      linarith
    have hs0 : 0 < √(((M + 1 : ℕ)) : ℝ) := lt_of_le_of_lt (div_nonneg aux_sym_9176 hδ.le) hsq
    have h_step_41736 : aux_sym_2804 y' * aux_sym_2804 ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hs0]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : aux_sym_2804 ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := h_step_14260
  rw [hn2]
  have h_step_25729 : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left h_step_11201 h_step_54337
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [h_step_14683]; field_simp
    linarith
  have h_step_54491 : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left h_step_53625 h_step_54337
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← h_step_21041]; ring
    linarith
  have h_step_18868 : 0 ≤ κ := (mul_nonneg hlo.le h_step_6812).trans h_step_11201
  have f1 : 0 ≤ (2 * (m : ℝ) + 1) * (θ * κ - t * (lo / hi) * ℓ) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ ε * (t * ℓ - θ * κ) := mul_nonneg hε0.le (by linarith)
  have aux_sym_2616 : 0 ≤ ε ^ 2 * (θ * κ) := mul_nonneg (sq_nonneg _) (mul_nonneg h_step_54337 h_step_18868)
  nlinarith [f1, f2, aux_sym_2616]

end aux_sym_9833.AuxNs2231
