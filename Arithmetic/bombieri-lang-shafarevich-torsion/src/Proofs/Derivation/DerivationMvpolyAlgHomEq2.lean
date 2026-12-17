import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs5647

open MvPolynomial aux_sym_8266.G aux_sym_8266.E

lemma aux_eq_lem_11835 (z : ℕ) (w : Fin 10) (h : w.val + 1 = z) : aux_sym_5967 z = aux_sym_277 w := by
  apply Finset.ext; intro i
  simp only [aux_sym_5967, aux_sym_277, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

lemma aeval_lt_lem_5 {aux_sym_9700 : Type} [Field aux_sym_9700] (η : Fin 10 → aux_sym_9700) (w : Fin 10) (c : Fin 10 → ℕ)
    (j : Fin 10) :
    aeval η (auxDef_696 w c j) = if j < w then η j - (c j : aux_sym_9700) * η w else η j := by
  unfold auxDef_696
  split_ifs <;> simp

lemma sum_eq_of_derivation_finset_lem_16 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (d0 : Derivation ℚ aux_sym_9700 aux_sym_9700) (s : Finset (Fin 10))
    (a : Fin 10 → aux_sym_9700) (d : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700) (x : aux_sym_9700) :
    (d0 + ∑ i ∈ s, a i • d i) x = d0 x + ∑ i ∈ s, a i * d i x := by
  classical
  rw [Derivation.add_apply]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

end aux_sym_8266.X.AuxNs5647

namespace aux_sym_8266.X

open MvPolynomial aux_sym_8266.G aux_sym_8266.E

theorem aux_lem_21665 (h_step_55372 : mvpolyDef_53) (h1b : mvpolyDef_115) (h_step_19117 : derivationMvpolyDef_9) : derivationMvpolyAevalDef_5 := by
  intro F _ _ z δ ξ m aux_sym_9700 _ _ η hG w hw l d hd hex aux_sym_3759 h_step_11800 aux_sym_8921
  classical
  have aux_sym_8090 := AuxNs5647.aux_eq_lem_11835 z w hw
  have aux_sym_6804 : aux_sym_3759 ≠ 0 := by
    rintro rfl; simp at aux_sym_8921
  have hpre : d w l ≠ 0 ∨ ∃ i, i < w ∧ d i l ≠ 0 := by
    obtain ⟨i, hi, aux_sym_5033⟩ := hex
    by_cases h_step_6445 : i = w
    · left; rw [← h_step_6445]; exact aux_sym_5033
    · right
      refine ⟨i, ?_, aux_sym_5033⟩
      rcases lt_or_gt_of_ne h_step_6445 with h | h
      · exact h
      · exfalso; rw [Fin.lt_def] at h; omega
  obtain ⟨c, hcb, hc0, aux_sym_8036, hlead⟩ :=
    h_step_55372 10 w aux_sym_3759 aux_sym_6804 (aux_sym_8090 ▸ h_step_11800) aux_sym_9700 (d w l) (fun i => d i l) hpre
  refine ⟨c, hcb, hc0, ⟨hlead, ?_⟩, ?_⟩
  · rw [(h1b 10 w c (aux_sym_3759.totalDegree + 1) hcb aux_sym_3759).1]; exact aux_sym_8921
  intro d' hd'
  set s : Finset (Fin 10) := Finset.univ.filter (fun i => i < w) with hs
  set D : Derivation ℚ aux_sym_9700 aux_sym_9700 := d w + ∑ i ∈ s, (c i : aux_sym_9700) • d i with hD
  have hwz : w.val < z := by omega
  have h_step_37090 : d' (η w) = 1 := by
    have := hd' w hwz
    dsimp only at this
    rw [AuxNs5647.aeval_lt_lem_5, if_neg (lt_irrefl w), if_pos rfl] at this
    exact this
  have h_step_43093 : ∀ j : Fin 10, j.val < z → d' (η j) = D (η j) := by
    intro j hj
    rw [hD, AuxNs5647.sum_eq_of_derivation_finset_lem_16]
    by_cases h_step_26083 : j = w
    · subst h_step_26083
      rw [h_step_37090, hd j hj j hj, if_pos rfl]
      rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (ne_of_gt hi.2), mul_zero]
    · have h_step_19727 : j < w := by
        rcases lt_or_gt_of_ne h_step_26083 with h | h
        · exact h
        · exfalso; rw [Fin.lt_def] at h; omega
      have h1 := hd' j hj
      dsimp only at h1
      rw [AuxNs5647.aeval_lt_lem_5, if_pos h_step_19727, if_neg h_step_26083, map_sub, Derivation.leibniz,
        h_step_37090, smul_eq_mul, mul_one] at h1
      have hcj : d' ((c j : aux_sym_9700)) = 0 := by
        have : ((c j : aux_sym_9700)) = algebraMap ℚ aux_sym_9700 (c j : ℚ) := by simp
        rw [this, Derivation.map_algebraMap]
      rw [hcj, smul_zero, add_zero, sub_eq_zero] at h1
      rw [h1, hd w hwz j hj, if_neg h_step_26083, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hd j hj j hj, if_pos rfl, mul_one]
      · intro i hi hij
        rw [hs, Finset.mem_filter] at hi
        rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (Ne.symm hij), mul_zero]
      · intro hj'; exfalso; apply hj'; rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h_step_19727⟩
  have hE : AuxNs1177 z η (d w + (d' - D)) w := by
    intro j hj
    rw [Derivation.add_apply, Derivation.sub_apply, h_step_43093 j hj, sub_self, add_zero]
    exact hd w hwz j hj
  obtain ⟨d0, _, huniq⟩ := h_step_19117 F aux_sym_9700 z δ ξ m η hG w hwz
  have e1 := huniq _ hE
  have e2 := huniq _ (hd w hwz)
  have h_step_45764 : d' = D := by
    have : d w + (d' - D) = d w := e1.trans e2.symm
    have h0 : d' - D = 0 := by
      have := congrArg (fun e => e - d w) this
      simpa using this
    exact sub_eq_zero.mp h0
  rw [h_step_45764, hD, AuxNs5647.sum_eq_of_derivation_finset_lem_16]
  convert aux_sym_8036 using 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end aux_sym_8266.X
