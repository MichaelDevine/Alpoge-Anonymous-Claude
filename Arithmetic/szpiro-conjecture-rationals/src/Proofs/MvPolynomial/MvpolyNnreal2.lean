import Proofs.MvPolynomial.MvpolyPrimeLogLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial aux_sym_10514

theorem aux_lem_9968 (h1 : AuxNs335) (h_step_17385 : finrankPrimeFinsetDef) (h1f : primeFinsetDef_6) (h2 : aux_sym_2246) (h_step_12823 : cardDef_119) (h_step_31623 : cardSumDef_12) (h_step_48768 : mvpolyLogCardDef_5) (h_step_256 : AuxNs4347)
    (h_step_42554 : eval_aux) (h_step_8106 : mvpolyPrimeCardDef_12) (h_step_11541 : logDef_131) (hT : auxDef_1757) (hV : mvpolyLogCardDef_4) (hR : mvpolyPrimeAevalDef_17) : auxDef_4576 := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M aux_sym_5952 hτ aux_sym_7039 hM h_step_19980
  have aux_sym_6640 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := h_step_12823 ι κ φ n s k hι hκ hφ hn hnk hs
  have h_step_44336 : 1 ≤ aux_sym_5464 k := le_trans aux_sym_6640 hk.le
  have h_step_15765 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_step_44336) aux_sym_5952
  obtain ⟨x, hA, hG, -⟩ := h_step_31623 ι φ s k hι hφ aux_sym_6640 hs g τ γ (fun j f => aux_sym_17 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((aux_sym_7039 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_15765.le, by
      rw [div_le_iff₀ h_step_15765]; linarith [((aux_sym_7039 j hj).1 f).2.2.2]⟩, (aux_sym_7039 j hj).2.2.1, (aux_sym_7039 j hj).2.2.2⟩)
  have hM' : aux_sym_17 M ≤ ((listDef_82 ι κ φ n s k x).k : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_step_15765.le)
  have h_step_35628 : ((F (listDef_82 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ aux_sym_5952
    exact_mod_cast (show F (aux_sym_5464 k) ≤ aux_decl_628 F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_step_44336))
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := hF _ (hwf x) (hT ι κ φ n s k x aux_sym_6640) J h_step_35628 M hM hM'
  refine ⟨q, hq, h_step_44009, aux_sym_5010, ?_⟩
  intro y e ρ h_step_25185 hρ h_step_16510
  obtain ⟨p, hp, N, h_step_3452, hkp, h_step_47642, aux_sym_4271, h_step_52211⟩ := aux_sym_3246 _ _
    (hV h_step_48768 h_step_11541 ι κ φ n s k hι hκ hφ hn hnk hs (F (aux_sym_5464 k)) J pl w g τ γ M q y e ρ x aux_sym_5952 hτ
      (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.1⟩) h_step_44009 h_step_25185 (fun i => (hρ i).1) h_step_16510 hA)
  refine ⟨p, hp, h_step_3452, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_3452 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, aux_sym_2075⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_step_16510 hz
  exact h_step_8106 h1 h_step_17385 h1f h2 h_step_256 h_step_42554 h_step_11541 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (aux_sym_5721 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => aux_sym_17 (mvpolyDef_204 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => aux_sym_17 (w i f) / J)
    (fun c => ⟨(hρ c).1.1, aux_sym_2075 c⟩) (fun j _ f => by rw [totalDegree_X]; exact aux_sym_6640) hkp h_step_47642 aux_sym_4271
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_step_52211 _ hrep) hA

end aux_sym_5167.E.AuxNs5223
