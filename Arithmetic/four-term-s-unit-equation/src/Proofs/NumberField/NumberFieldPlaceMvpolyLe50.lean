module
public import Proofs.WittVector.WittNumberFieldPlace5
public import Proofs.MvPolynomial.MvpolySubmodulePrime5

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

private theorem aux_le_lem_4573 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [aux_sym_7133]
  linarith

private theorem aux_le_lem_8466 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ aux_sym_2211 x :=
  Real.log_nonneg (le_max_left _ _)

private theorem finrank_norm_le_lem {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    aux_sym_17 (Algebra.norm ℤ x) ≤ finrank ℚ F * aux_sym_2211 x := by
  set h := max 1 (house (x : F))
  have h1 : 1 ≤ h := le_max_left _ _
  have hw : ∀ w : InfinitePlace F, w (x : F) ≤ h := fun w => by
    rw [← w.norm_embedding_eq]
    exact (norm_embedding_le_house _ _).trans (le_max_right _ _)
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F := by
    have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [e, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _)
      fun w _ => pow_le_pow_left₀ (by positivity) (hw w) _
  have hmax : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F :=
    max_le (one_le_pow₀ h1) hN
  calc aux_sym_17 (Algebra.norm ℤ x) ≤ Real.log (h ^ finrank ℚ F) :=
        Real.log_le_log (by positivity) hmax
    _ = finrank ℚ F * aux_sym_2211 x := by rw [Real.log_pow]; rfl

private theorem aux_le_lem_2402 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b d k : ℕ} (hb : 2 ≤ b) (hd : d ≤ b)
    (hk : k ≤ b) : 5 * k * (d + 1) * b ≤ G b := by
  have h4 : (b + 2) ^ 4 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 5 * k * (d + 1) * b ≤ (b + 2) ^ 4 := by
    have h1 : 5 * k * (d + 1) * b ≤ 5 * b * (b + 1) * b := by gcongr
    have e1 : 5 * b * (b + 1) * b = 5 * b ^ 3 + 5 * b ^ 2 := by ring
    have e2 : (b + 2) ^ 4 = b ^ 4 + 8 * b ^ 3 + 24 * b ^ 2 + 32 * b + 16 := by ring
    omega
  exact hp.trans (h4.trans (hG.2 b))

private theorem aux_le_lem_5425 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b K : ℕ} (hK : K ≤ G b) :
    G K + 1 ≤ G^[99] b := by
  have hlt : ∀ x, x < G x := fun x => (Nat.lt_succ_self x).trans_le
    ((Nat.le_add_right _ 1).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 x)))
  have aux_sym_8526 : id ≤ G := fun x => (hlt x).le
  calc G K + 1 ≤ G (G K) := hlt _
    _ ≤ G^[3] b := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      exact hG.1 (hG.1 hK)
    _ ≤ G^[96] (G^[3] b) := Function.id_le_iterate_of_id_le aux_sym_8526 96 _
    _ = G^[99] b := (Function.iterate_add_apply G 96 3 b).symm

theorem aux_lem_15123 : auxDef_11394 := by
  intro G G' hL h_step_31614 d ι κ _ _ n s k hn hk
  set b := d + card ι + card κ + n + s + k with h_step_42297
  set c := 5 * k * (d + 1) with h_step_12036
  have hc : 0 < c := by positivity
  have aux_sym_8713 : k ≤ b := by omega
  have hK : c * b ≤ G b := aux_le_lem_2402 hL.1 (by omega) (by omega) aux_sym_8713
  have hcb : ∀ x, x ≤ b → x ≤ c * b := fun x hx => hx.trans (Nat.le_mul_of_pos_left b hc)
  have h_step_54400 : k ≤ c * b := hcb k aux_sym_8713
  have hC := h_step_31614 d ι κ n s (c * b) (hcb _ (by omega)) (hcb _ (by omega)) (hcb _ (by omega)) hn
    (hcb _ (by omega)) (hcb _ (by omega))
  set Q : ℝ := (G (c * b) : ℝ)
  have h_step_17208 : 0 ≤ Q := Nat.cast_nonneg _
  have hQ : 0 < Q + 1 := by positivity
  refine ⟨1 / (Q + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    have h : ((G (c * b) : ℕ) : ℝ) + 1 ≤ G' b := by
      exact_mod_cast (aux_le_lem_5425 hL.1 hK).trans (hL.2 b)
    exact h
  intro F _ _ hd J z r u g τ γ M h_step_54600 hz hr hg hM h_step_19980
  have scale : ∀ x : ℝ, x ≤ 1 / (Q + 1) * J → (Q + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  have hD1 := aux_le_lem_4573 F
  have h_step_12722 := scale _ h_step_54600
  have hJ1 : Q + 1 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [h_step_12036]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_16957 : J ≤ c * J := by nlinarith
  have h_step_2843 : (k : ℝ) ≤ b := by exact_mod_cast aux_sym_8713
  have h_step_11496 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  obtain ⟨p, hp, σ, h_step_41104, hkp, hnorm, hG⟩ :=
    hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by linarith)
    (by
      have : Q * aux_sym_7133 F ≤ (Q + 1) * aux_sym_7133 F := by nlinarith
      have e : aux_sym_7133 F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans h_step_54400, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 := aux_le_lem_8466 ((r i).coeff a)
      have h2 : Q * aux_sym_2211 ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans h_step_16957)
    (fun j hj => by
      obtain ⟨hg1, h_step_29846, hγ⟩ := hg j hj
      have hn1 : aux_sym_17 (Algebra.norm ℤ (z (u j))) ≤ d * aux_sym_2211 (z (u j)) := by
        have := finrank_norm_le_lem (z (u j))
        rwa [hd] at this
      have aux_sym_10234 : aux_sym_2211 (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans h_step_54400, ?_, div_nonneg h_step_29846 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left aux_sym_10234 aux_sym_6653]
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [h_step_11496]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_step_2843 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_step_11496]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_step_16957 h_step_35628.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_step_41104, lt_of_le_of_lt h_step_54400 hkp, hnorm, fun Q hQ' =>
    hG Q (aux_sym_5167.aux_sym_10678.Core.le_of_prime_lem_60 p _ n h_step_54400 hcpos _ _ γ _ s hQ')⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
