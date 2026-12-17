import Proofs.WittVector.WittMvpolySubmodule26

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial

theorem aux_decl_488 (hS : cardDef_147) (hP : AuxNs1286) (aux_sym_9141 : mvpolyPrimeLogDef_5) (h_step_13759 : mvpolyPrimeCardDef_2) (hK : mvpolyPrimeCardDef_4) (aux_sym_779 : ℕ → ℕ)
    (hQ : cardDef_15 aux_sym_779) : cardDef_25 (aux_sym_3576 aux_sym_779) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M aux_sym_5952 hz hρ hu hM h_step_19980
  obtain ⟨hι', hκ', hφ', hn', hs', h_step_3248, aux_sym_6640⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : aux_sym_10514.mvpolyEvalSumDef_2 s k (aux_sym_3576 aux_sym_779 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_9943 : aux_sym_779 (aux_sym_1369 k) + 1 ≤ aux_sym_3576 aux_sym_779 k := by
    unfold aux_sym_3576 aux_sym_1369
    calc aux_sym_779 (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (aux_sym_779 (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (aux_sym_779 (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (aux_sym_779 (aux_sym_1369 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := aux_sym_5952
  have h_step_15765 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le aux_sym_9943) aux_sym_5952
  have h_step_35628 : ((aux_sym_779 (aux_sym_1369 k) : ℕ) : ℝ) ≤ auxDef_12700 k * J := by
    have h1 : ((aux_sym_779 (aux_sym_1369 k) : ℕ) : ℝ) ≤ (aux_sym_3576 aux_sym_779 k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans aux_sym_9943
    have h2 : (1 : ℝ) ≤ auxDef_12700 k := by exact_mod_cast (show 1 ≤ auxDef_12700 k by unfold auxDef_12700; omega)
    exact h1.trans (aux_sym_5952.trans (le_mul_of_one_le_left h_step_15765.le h2))
  obtain ⟨hτ', aux_sym_7039, aux_sym_7333, h_step_7713⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (aux_sym_3576 aux_sym_779 k) J z ρ u g τ γ M h_step_15765 hH hM h_step_19980
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := hQ (auxDef_1121 ι φ s) (auxDef_12142 κ φ s) φ n s (aux_sym_1369 k) hι' hκ' hφ' hn hn' hs'
    (auxDef_12700 k * J) (aux_sym_671 s) (fun j f => eval z (u j f)) g (aux_decl_585 n k τ u) (auxDef_6641 k γ) (M' s z u M) h_step_35628 hτ' aux_sym_7039 aux_sym_7333 h_step_7713
  obtain ⟨hrel, h_step_10562⟩ := h_step_13759 ι κ φ n s k hι hκ hφ hn hnk hs (aux_sym_3576 aux_sym_779 k) (aux_sym_779 (aux_sym_1369 k)) J z ρ u g τ γ q hJ' aux_sym_9943 hH hq aux_sym_5010
  obtain ⟨p, hp, h_step_3452, hkp, h_step_12634⟩ := aux_sym_3246 (y' n k q J z u) (e' n k q J τ z u) (mvpolyDef_326 n k τ ρ u)
    (aux_sym_9141 ι κ φ n s k hι hκ hφ hn hnk hs (aux_sym_3576 aux_sym_779 k) (aux_sym_779 (aux_sym_1369 k)) J z ρ u g τ γ q hJ' aux_sym_9943 hH hq aux_sym_5010) hrel h_step_10562
  refine ⟨p, hp, fun hd => h_step_3452 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans h_step_3248 hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (aux_sym_3576 aux_sym_779 k) J z ρ u g τ γ q h_step_15765 hH p
    (fun h => h_step_3452 (Dvd.dvd.mul_right h _)) h_step_12634

theorem aux_lem_32765 (hS : cardDef_147) (hP : AuxNs1286) (aux_sym_9141 : mvpolyPrimeLogDef_5) (h_step_13759 : mvpolyPrimeCardDef_2) (hK : mvpolyPrimeCardDef_4) : aux_sym_5167.E.AuxNs5223 :=
  fun aux_sym_779 hQ => aux_decl_488 hS hP aux_sym_9141 h_step_13759 hK aux_sym_779 hQ

theorem aux_lem_24649 (hS : cardDef_147) (hP : AuxNs1286) (aux_sym_9141 : mvpolyPrimeLogDef_5) (h_step_13759 : mvpolyPrimeCardDef_2) (hKc : auxDef_4944) (aux_sym_5082 : mvpolyPrimeDef_27) (hKs : auxDef_13722) :
    aux_sym_5167.E.AuxNs5223 :=
  aux_lem_32765 hS hP aux_sym_9141 h_step_13759 (hKs hKc aux_sym_5082)

theorem aux_lem_31262 (hS : cardDef_147) (hP : AuxNs1286) (aux_sym_9141 : mvpolyPrimeLogDef_5) (h_step_13759 : mvpolyPrimeCardDef_2) (h1 : AuxNs5244) (h2 : mvpolyPrimeDef_26)
    (h3 : mvpolyPrimeDef_24) (h4 : auxDef_11788) (h5 : mvpolyPrimeCoeffDef_21) (hBC : mvpolyPrimeCoeffDef_2) (h_step_12645 : mvpolyCardDef_15) (hC : auxDef_13772)
    (aux_sym_5082 : mvpolyPrimeDef_27) (hKs : auxDef_13722) : aux_sym_5167.E.AuxNs5223 :=
  aux_lem_24649 hS hP aux_sym_9141 h_step_13759 (hC h1 h2 h3 h4 h5 hBC h_step_12645) aux_sym_5082 hKs

theorem aux_lem_17894 (hS : cardDef_147) (hP : AuxNs1286) (aux_sym_9141 : mvpolyPrimeLogDef_5) (h_step_13759 : mvpolyPrimeCardDef_2) (h1 : AuxNs5244) (h2 : mvpolyPrimeDef_26) (hB : primeCoeffDef_2)
    (hW : wittPrimeFinsetDef_5) (h_step_33053 : wittMvpolyPrimeDef_20) (h_step_2868 : mvpolyPrimeCoeffDef_18) (hRT : auxDef_4125) (hBC : mvpolyPrimeCoeffDef_2) (h_step_44540 : AuxNs1730)
    (h5 : mvpolyPrimeCoeffDef_21) (h_step_12645 : mvpolyCardDef_15) (hC : auxDef_13772) (aux_sym_5082 : mvpolyPrimeDef_27) (hKs : auxDef_13722) : aux_sym_5167.E.AuxNs5223 :=
  aux_lem_24649 hS hP aux_sym_9141 h_step_13759
    (hC h1 h2 (hRT h1 h2 hB hW h_step_33053 h_step_2868) (h_step_44540 h1 h2 hBC) h5 hBC h_step_12645) aux_sym_5082 hKs

end aux_sym_5167.E.AuxNs5223
