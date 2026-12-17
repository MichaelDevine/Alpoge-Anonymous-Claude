import Proofs.WittVector.WittNumberFieldMvpoly36
import Proofs.MvPolynomial.MvpolyNnrealCardLe2

noncomputable section
namespace aux_sym_5167.AuxNs403
open D E E.AuxNs5223 MvPolynomial

theorem aux_lem_17250 : cardDef_75 := by
  intro ι κ φ _ _ _ n s k J₀ Q hι hκ hφ hn hnk hs hC
  obtain ⟨-, -, -, -, -, h_step_3248, aux_sym_6640⟩ := aux_sym_7774 ι κ φ n s k hι hκ hφ hn hnk hs
  intro J z ρ u g τ γ M aux_sym_5952 hz hρ hu hM h_step_19980
  have hH : aux_sym_10514.mvpolyEvalSumDef_2 s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hX : 0 < (10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 :=
    pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos aux_sym_6640 8)) (Nat.succ_pos Q)) 2
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_right J₀ _)).trans aux_sym_5952
  have h_step_15765 : (0 : ℝ) < J := (Nat.cast_pos.mpr hX).trans_le hJ'
  have h_step_35628 : ((J₀ : ℕ) : ℝ) ≤ auxDef_12700 k * J := by
    have h1 : ((J₀ : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_left J₀ _)).trans aux_sym_5952
    have h2 : (1 : ℝ) ≤ auxDef_12700 k := by exact_mod_cast (show 1 ≤ auxDef_12700 k by unfold auxDef_12700; omega)
    exact h1.trans (le_mul_of_one_le_left h_step_15765.le h2)
  obtain ⟨hτ', aux_sym_7039, aux_sym_7333, h_step_7713⟩ := aux_sym_7519 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ M h_step_15765 hH hM h_step_19980
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := hC (auxDef_12700 k * J) (aux_sym_671 s) (fun j f => eval z (u j f)) g (aux_decl_585 n k τ u) (auxDef_6641 k γ)
    (M' s z u M) h_step_35628 hτ' aux_sym_7039 aux_sym_7333 h_step_7713
  obtain ⟨hrel, h_step_10562⟩ := aux_lem_23704 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ'
    le_rfl hH hq aux_sym_5010
  obtain ⟨p, hp, h_step_3452, hkp, h_step_12634⟩ := aux_sym_3246 (y' n k q J z u) (e' n k q J τ z u) (mvpolyDef_326 n k τ ρ u)
    (aux_sym_9141 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ' le_rfl hH hq aux_sym_5010) hrel h_step_10562
  refine ⟨p, hp, fun hd => h_step_3452 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans h_step_3248 hkp, ?_⟩
  exact AuxStruct14.aux_sym_9364 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ q h_step_15765 hH p
    (fun h => h_step_3452 (Dvd.dvd.mul_right h _)) h_step_12634

end aux_sym_5167.AuxNs403
