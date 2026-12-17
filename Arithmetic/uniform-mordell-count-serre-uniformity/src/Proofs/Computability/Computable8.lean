import Proofs.Computability.Computable25
import Proofs.NumberField.NumberFieldIdealPrime
import Proofs.MvPolynomial.MvpolyZmodPrime

namespace aux_sym_5167.E.AuxNs377
open aux_sym_5167.aux_sym_349

theorem aux_lem_22812 (hP : computableDef_146) (hC : computableDef_125) (hK : computableDef_194) (hA : computableDef_30) : aux_sym_5167.E.computableDef_54 := by
  intro aux_sym_10515 cF h_step_40735 hcF hO hF h_step_7740 hG h_step_18872 h_step_9538
  obtain ⟨s, aux_sym_2417, kf, hmf, hkf, hc⟩ := h_step_18872
  obtain ⟨F, hFc, hF'⟩ := h_step_9538
  have hk : Computable₂ fun d t => aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t)) :=
    hK hP hC s aux_sym_2417 kf hmf hkf
  have hS : Computable₂ fun d t => aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t))) :=
    h_step_40735.comp₂ hk
  have aux_sym_5952 : Computable₂ fun d t => F (aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ aux_sym_5952 (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t)))) + 1) *
      aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF aux_sym_5952 hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact aux_sym_7083 _ _
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_374 s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t)) hd (aux_le_lem_6752 d t)
  obtain ⟨k, hk⟩ : ∃ k, k = aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (by nlinarith) hs
  have h_step_31614 := hF' (AuxStruct24 (aux_sym_9056 d t) × Fin d) (Fin 7 × Fin d) Unit (aux_sym_2417 (aux_sym_9989 s d t) + 1) (d + 1) (aux_sym_10515 k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans h_step_3248) (h3.trans h_step_3248)
  have h_step_29086 := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 h_step_31614
  rw [hk] at h_step_29086
  exact hG cF hF h_step_7740 s (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t)) d t _ _ hd (hc _) h_step_29086

theorem aux_lem_18969 (hP : computableDef_146) (hH : coprimeLogDef_3) (hV : idealPrimeDef_4) (hI : idealDef_58) (hN : auxDef_10982) (hQ : auxDef_7632) :
    aux_sym_5167.E.auxDef_5735 := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)

end aux_sym_5167.E.AuxNs377
