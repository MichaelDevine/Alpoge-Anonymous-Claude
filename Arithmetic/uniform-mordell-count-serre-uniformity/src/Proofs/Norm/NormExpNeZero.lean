module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open Real

namespace AuxNs2686

private lemma aux_ne_zero_lem_677 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private lemma aux_lem_31159 (l : ℝ) (T : ℕ) : Odd (auxDef_4828 l T) := by
  unfold auxDef_4828
  exact odd_two_mul_add_one _

private lemma norm_exp_le_lem_32 (Λ : PeriodPair) (p T a : ℕ) (l : ℝ) (hp : 0 < p) (ha : a ≤ T)
    (hω : ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100)) :
    (p : ℝ) * (a + 1) * expDef_11 p T l ≤ Real.exp (-l ^ 2) * ‖Λ.ω₁‖ := by
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_677 Λ)
  have h_step_40546 : (0 : ℝ) < p := by exact_mod_cast hp
  have hE : 0 < Real.exp (l / 100) := Real.exp_pos _
  have hr : 0 < Real.exp (-l ^ 2) := Real.exp_pos _
  have h_step_22780 : (a : ℝ) + 1 ≤ T + 1 := by gcongr
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hinv : 1 ≤ ‖Λ.ω₁‖ * Real.exp (l / 100) := by
    rw [inv_le_iff_one_le_mul₀ hw] at hω
    rwa [mul_comm] at hω
  unfold expDef_11
  rw [show (p : ℝ) * (a + 1) * (Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))) =
      Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) / Real.exp (l / 100) by
    field_simp]
  rw [div_le_iff₀ hE]
  have hq : ((a : ℝ) + 1) / (T + 1) ≤ 1 := by rw [div_le_one hT]; exact h_step_22780
  calc Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) ≤ Real.exp (-l ^ 2) * 1 := by gcongr
    _ ≤ Real.exp (-l ^ 2) * (‖Λ.ω₁‖ * Real.exp (l / 100)) := by gcongr
    _ = Real.exp (-l ^ 2) * ‖Λ.ω₁‖ * Real.exp (l / 100) := by ring

end AuxNs2686

open AuxNs2686 in
theorem aux_lem_6840 : AuxNs2686 := by
  intro h_step_14333 h_step_39011 h_step_55853 h_step_32369 h_step_46287 p _ Λ N T l S S' G G' c hp3 hodd hl h_step_23599 hω aux_sym_7039 hT h_step_18917 hN hG hG' hc hcb h_step_34090 a ha k hk
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_677 Λ)
  obtain ⟨hrn, h_step_32379, h_step_34666⟩ := h_step_46287 p N T l ‖Λ.ω₁‖ hp3 hl hw hω aux_sym_7039 hT h_step_18917 hN
  have aux_sym_2961 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hY : (1 : ℝ) ≤ l ^ 7 := one_le_pow₀ aux_sym_2961
  have aux_sym_9572 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ aux_sym_2961) hT
    exact_mod_cast this
  have h_step_32163 : 1 / (8 * l) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h_step_45546 : Real.exp (-l ^ 2) ≤ 1 / 4 := h_step_32379.trans h_step_32163
  have aux_sym_4352 : Real.exp (-l ^ 2) ≤ 1 / 2 := h_step_45546.trans (by norm_num)
  have hn₁ : 1 ≤ auxDef_4828 l T := by unfold auxDef_4828; omega
  have hbounds := h_step_39011 p Λ l (l ^ 7) (N * 2 ^ T * Real.exp l) S S' G G' c (by positivity) hG hG' hc hcb
  obtain ⟨hA1, hA2, h_step_55255⟩ := hbounds
  have aux_sym_9549 := h_step_14333 (sumDef_71 G G' c) (l ^ 7) (auxDef_8000 p N T l ‖Λ.ω₁‖)
    (Real.exp (-(3 * l ^ 2 * T))) (Real.exp (-l ^ 2)) (auxDef_4828 l T) (2 * T)
    (aux_lem_31159 l T) hY (by omega) (Real.exp_pos _) aux_sym_4352 hA1 hA2
    (fun t s ht hs => ⟨(h_step_55255 t s ht hs).1, by
      refine (h_step_55255 t s ht hs).2.trans ?_
      unfold auxDef_8000; linarith⟩)
    (fun i hi j hj => by simpa using h_step_34090 i hi j hj)
  have hσ : (0 : ℝ) < (8 * l) ^ (-(12 * l * l ^ 7)) := Real.rpow_pos_of_pos (by linarith) _
  have hR : 0 < expDef_11 p T l := by unfold expDef_11; positivity
  have h_step_31635 := h_step_32369 p Λ c S S' (sumDef_71 G G' c) a k (auxDef_4828 l T) (Real.exp (-l ^ 2))
    (expDef_11 p T l) (expDef_65 p N T l ‖Λ.ω₁‖) ((8 * l) ^ (-(12 * l * l ^ 7)))
    hodd h_step_23599 hn₁ hR hσ hrn h_step_45546 (norm_exp_le_lem_32 Λ p T a l (by omega) ha hω)
    (fun t ht => ⟨hG.2.1 t (ht.trans h_step_32379), hG'.2.1 t (ht.trans h_step_32379)⟩)
    (fun t s ht hs => by simpa [expDef_65] using aux_sym_9549 t s ht hs)
    (fun t s ht aux_sym_1270 => h_step_55853 p Λ l (l ^ 7) S S' G G' c t s hodd h_step_23599 (by positivity) hG hG' ht aux_sym_1270)
  exact h_step_31635.trans_lt (h_step_34666 k hk)

end AuxNs3019.AuxNs6114.AuxNs4897
