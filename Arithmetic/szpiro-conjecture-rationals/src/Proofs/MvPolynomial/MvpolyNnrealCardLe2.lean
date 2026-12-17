import Proofs.MvPolynomial.MvpolyNnrealCard2
import Proofs.General.AuxLemmas618

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxStruct14
open E aux_sym_4249 MvPolynomial
open E.AuxNs5223

theorem card_le_lem_276 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (auxDef_1121 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (auxDef_12142 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ aux_sym_1369 k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h_step_45654 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have aux_sym_9233 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have h_step_36873 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have h_step_54237 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have h_step_10197 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [aux_sym_1369, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem aux_sym_9364 : mvpolyPrimeCardDef_4 :=
  aux_lem_14167 (aux_lem_22740 aux_lem_31158 aux_lem_26110 (aux_lem_20176 aux_lem_31158 aux_lem_26110 aux_lem_3278 aux_lem_25384 aux_lem_12287 aux_lem_26609)
    (aux_lem_8235 aux_lem_31158 aux_lem_26110 aux_lem_20942) aux_lem_26186 aux_lem_20942 aux_lem_5723) aux_sym_5082

theorem aux_lem_7571 : auxDef_3064 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  show AuxStruct12 ι κ φ n s k (aux_sym_3576 (F (6 * a ^ 2)) k) (aux_sym_3576 (F (6 * a ^ 2)) k)
  set aux_sym_779 : ℕ → ℕ := F (6 * a ^ 2)
  have h_step_40257 := hι.trans hak
  have h_step_50489 := hκ.trans hak
  have h_step_8811 := hφ.trans hak
  have hnk := hna.trans hak
  have hsk := hs.trans hak
  obtain ⟨hι', hκ', hφ', hn', hs', h_step_35688⟩ := card_le_lem_276 (κ := κ) hι hκ hφ hn hna hs hak
  obtain ⟨-, -, -, -, -, h_step_3248, aux_sym_6640⟩ := aux_sym_7774 ι κ φ n s k h_step_40257 h_step_50489 h_step_8811 hn hnk hsk
  intro J z ρ u g τ γ M aux_sym_5952 hz hρ hu hM h_step_19980
  have hH : aux_sym_10514.mvpolyEvalSumDef_2 s k (aux_sym_3576 aux_sym_779 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k aux_sym_6640; omega)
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
  obtain ⟨hτ', aux_sym_7039, aux_sym_7333, h_step_7713⟩ :=
    aux_sym_7519 ι κ φ n s k h_step_40257 h_step_50489 h_step_8811 hn hnk hsk (aux_sym_3576 aux_sym_779 k) J z ρ u g τ γ M h_step_15765 hH hM h_step_19980
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := hF (auxDef_1121 ι φ s) (auxDef_12142 κ φ s) φ n s (6 * a ^ 2) (aux_sym_1369 k) hι' hκ' hφ' hn hn' hs'
    h_step_35688 (auxDef_12700 k * J) (aux_sym_671 s) (fun j f => eval z (u j f)) g (aux_decl_585 n k τ u) (auxDef_6641 k γ) (M' s z u M) h_step_35628 hτ' aux_sym_7039 aux_sym_7333 h_step_7713
  obtain ⟨hrel, h_step_10562⟩ := aux_lem_23704 ι κ φ n s k h_step_40257 h_step_50489 h_step_8811 hn hnk hsk (aux_sym_3576 aux_sym_779 k) (aux_sym_779 (aux_sym_1369 k)) J z ρ
    u g τ γ q hJ' aux_sym_9943 hH hq aux_sym_5010
  obtain ⟨p, hp, h_step_3452, hkp, h_step_12634⟩ := aux_sym_3246 (y' n k q J z u) (e' n k q J τ z u) (mvpolyDef_326 n k τ ρ u)
    (aux_sym_9141 ι κ φ n s k h_step_40257 h_step_50489 h_step_8811 hn hnk hsk (aux_sym_3576 aux_sym_779 k) (aux_sym_779 (aux_sym_1369 k)) J z ρ u g τ γ q hJ' aux_sym_9943 hH hq aux_sym_5010) hrel h_step_10562
  refine ⟨p, hp, fun hd => h_step_3452 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans h_step_3248 hkp, ?_⟩
  exact aux_sym_9364 ι κ φ n s k h_step_40257 h_step_50489 h_step_8811 hn hnk hsk (aux_sym_3576 aux_sym_779 k) J z ρ u g τ γ q h_step_15765 hH p
    (fun h => h_step_3452 (Dvd.dvd.mul_right h _)) h_step_12634

end aux_sym_5167.AuxStruct14
