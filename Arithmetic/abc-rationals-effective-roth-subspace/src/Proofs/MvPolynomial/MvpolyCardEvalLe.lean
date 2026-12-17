import Proofs.MvPolynomial.MvpolySubmodulePrimeMono
import Proofs.Prime.CoprimeLogCard2

noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_5167 aux_sym_5167.E MvPolynomial

private theorem card_le_lem_276 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a)
    (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (auxDef_6520 ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (auxDef_12439 κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ auxDef_12524 k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have h_step_45654 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have h_step_3248 : k ≤ k * k := Nat.le_mul_self k
  have h_step_54237 : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [auxDef_12524, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem of_card_lem_18 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k)
    (hF : mvpolyPrimeLogDef_3 (auxDef_6520 ι φ s) (auxDef_12439 κ φ s) φ n s (auxDef_12524 k) J₀ Q) :
    AuxStruct12 ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1) := by
  intro J z ρ u g τ γ M aux_sym_5952 hz hρ hu hM h_step_19980
  obtain ⟨-, -, -, -, -, h_step_3248, hk⟩ := card_le_lem_387 hι hκ hφ hn hnk hs
  have hC : aux_sym_10514.mvpolyEvalSumDef_2 s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans aux_sym_5952
  have h_step_15765 : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have h_step_35628 : (J₀ : ℝ) ≤ auxDef_4985 k * J := by
    have h : (1 : ℝ) ≤ auxDef_4985 k := by unfold auxDef_4985; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans aux_sym_5952).trans (le_mul_of_one_le_left h_step_15765.le h)
  obtain ⟨hτ', aux_sym_7039, aux_sym_7333, h_step_7713⟩ := eval_sum_ne_zero_of_mvpoly_lem hι hκ hφ hn hnk hs h_step_15765 hC hM h_step_19980
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := hF (auxDef_4985 k * J) (auxDef_7279 s)
    (fun j f => eval z (u j f)) g (mvpolyDef_167 n k τ u) (auxDef_2740 k γ) (mvpolyEvalProdDef_2 s z u M)
    h_step_35628 hτ' aux_sym_7039 aux_sym_7333 h_step_7713
  obtain ⟨p, hp, h_step_3452, hkp, h_step_12634⟩ := aux_sym_3246 (mvpolyEvalDef_49 n k q J z u)
    (mvpolyDef_246 n k q J τ z u) (mvpolyDef_103 n k τ ρ u)
    (fun l => log_le_of_mvpoly_prime_lem hι hκ hφ hn hnk hs hJ' le_rfl hC hq aux_sym_5010 l)
    (fun i => aeval_eq_zero_of_mvpoly_prime_lem hι hκ hφ hn hnk hs hJ' le_rfl hC hq aux_sym_5010 i)
    (fun j hj f => eval_eq_of_mvpoly_lem_12 z u hj f)
  refine ⟨p, hp, fun hd => h_step_3452 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    h_step_3248.trans hkp, ?_⟩
  exact of_mvpoly_prime_lem_12 hι hκ hφ hn hnk hs h_step_15765 hC p (fun h => h_step_3452 (dvd_mul_of_dvd_left h _))
    h_step_12634

theorem aux_lem_7571 : aux_sym_6479.auxDef_3064 := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', h_step_35688⟩ := card_le_lem_276 (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    card_le_lem_387 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h : B ((4 * s + 2) * a) s n (auxDef_12524 k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (auxDef_12524 k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (of_card_lem_18 ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) h_step_35688 hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h

end aux_sym_4781.AuxNs1107
